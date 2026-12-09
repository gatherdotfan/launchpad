# make          the program: build/launchpad.so (needs Lean 4.36: lean-toolchain)
# make test     run it in LiteSVM (Agave's runtime): tests/src/bin/launchpad.rs, then lean-amm's own
#               tests (tests/src/main.rs) on lean-amm's unchanged program, build/lean_amm.so
# make proofs   what each theorem of LeanAmm.Math rests on
# make audit    the checks behind PROOFS.md (scripts/audit.sh)
# make witness  record witness/<name>.bin from the tests, for LaunchpadProofs/WitnessRuns.lean
# make refine IMAGE=<leanClient>/build/image   the compiled program against its Lean source, on every input
#               the tests give it and on mutations of them: same exit, same bytes left (scripts/refine.sh). The
#               source runs under Agave's runtime rules (RefineRuntime.lean); REFINE=refine for lean-svm's alone
# make refine-ex IMAGE=…   the same for lean-svm's nine example programs, on the inputs its own tests give them
# make proven   lean-svm's example programs built, and the kernel checks that the bytes of each one in
#               PROVEN do what its Lean source says (the kit's Spec/: the semantics; AmmSpec/Built: this build, AmmSpec/Proofs)
# make autoproof   the same with no proof by hand: for each program in AUTO, scripts/proof-gen.mjs writes the theorem
#               (AmmSpec/Auto/<name>.lean) and refine_auto (Spec/Auto.lean) proves it; what it covers: Spec/AUTO.md
# make spec-check IMAGE=…   the semantics those proofs use (Spec/Sbpf.lean) against leanClient's model, case by case
# make web      the site's bundle, ../web/app.js
# make onchain PROGRAM=<address> [URL=…]   is that program this build, the one the proofs are about?
# make built-words   are the words the bytecode proof is about (AmmSpec/Built/lean_amm.lean) this build's?
# make verify-image   the image solana-verify builds it in (verify/Dockerfile)
KIT ?= .lake/packages/lean-solana-kit
LAKE ?= lake

build/launchpad.so: Launchpad.lean Launchpad/*.lean LeanAmm.lean LeanAmm/*.lean lakefile.toml lean-toolchain
	$(LAKE) build
	mkdir -p build
	$(LAKE) exe lean-svm build Launchpad.Program Launchpad.entrypoint -o build/launchpad.so
	sha256sum build/launchpad.so

# lean-amm's own program, unchanged: the code the launchpad reuses, and what lean-amm's proofs are about
build/lean_amm.so: LeanAmm.lean LeanAmm/*.lean lakefile.toml lean-toolchain
	$(LAKE) build LeanAmm
	mkdir -p build
	$(LAKE) exe lean-svm build LeanAmm.Program LeanAmm.entrypoint -o build/lean_amm.so
	sha256sum build/lean_amm.so

test: build/launchpad.so build/lean_amm.so
	cargo run --release --manifest-path tests/Cargo.toml --bin launchpad
	cargo run --release --manifest-path tests/Cargo.toml --bin launchpad-tests

audit:
	bash scripts/audit.sh

# witness/<name>.bin: each instruction's first successful run in the tests, recorded for
# LaunchpadProofs/WitnessRuns.lean (the loader's input, the clock, the program's accounts after)
witness: build/launchpad.so
	rm -rf witness && mkdir witness
	LAUNCHPAD_DUMP=$(CURDIR)/witness cargo run --release --manifest-path tests/Cargo.toml --bin launchpad

proofs:
	$(LAKE) build LaunchpadProofs
	$(LAKE) env lean scripts/Axioms.lean

REFINE ?= refine2
refine: build/lean_amm.so
	$(LAKE) build refine refine2
	rm -rf build/refine && mkdir -p build/refine/cases
	CAPTURE_DIR=$(CURDIR)/build/refine/cases cargo run --release --manifest-path tests/Cargo.toml --bin launchpad-tests > /dev/null
	node scripts/refine-mutate.mjs build/refine/cases build/refine/mutated 2 1
	REFINE=$(REFINE) scripts/refine.sh build/refine/cases $(IMAGE)
	REFINE=$(REFINE) scripts/refine.sh build/refine/mutated $(IMAGE)

onchain: build/launchpad.so
	$(LAKE) build
	scripts/onchain.sh $(PROGRAM) $(or $(URL),mainnet-beta)

built-words: build/lean_amm.so
	KIT=$(KIT) scripts/built-words.sh

verify-image:
	docker build -t lean-amm-verify verify

web:
	cd ../web && npm ci && npm run build

EXAMPLES = Noop:noop Counter:counter Vault:vault HashCheck:hashcheck Amm:amm Lending:lending DutchAuction:dutch_auction \
	BondingCurve:bonding_curve CompilerRegression:compiler_regression
refine-ex:
	$(LAKE) build Examples refine-ex
	rm -rf build/lsvm && mkdir -p build/lsvm/build build/lsvm/cases
	for p in $(EXAMPLES); do $(LAKE) exe lean-svm build Examples.$${p%%:*} Examples.$${p%%:*}.entrypoint \
		-o build/lsvm/build/$${p##*:}.so > /dev/null; done
	cp -r .lake/packages/lean-svm/svm-runner build/lsvm/ && (cd build/lsvm && patch -s -p1 < ../../scripts/svm-runner-capture.patch)
	cd build/lsvm/svm-runner && cargo build --release -q
	CAPTURE_DIR=$(CURDIR)/build/lsvm/cases build/lsvm/svm-runner/target/release/svm-runner > /dev/null 2>&1 || true
	node scripts/refine-mutate.mjs build/lsvm/cases build/lsvm/mutated 40 7
	scripts/refine-ex.sh build/lsvm/cases $(IMAGE)
	scripts/refine-ex.sh build/lsvm/mutated $(IMAGE)

PROVEN = Noop:noop Counter:counter Vault:vault HashCheck:hashcheck
proven:
	$(LAKE) build Examples
	mkdir -p build/lsvm/build
	for p in $(PROVEN); do $(LAKE) exe lean-svm build Examples.$${p%%:*} Examples.$${p%%:*}.entrypoint \
		-o build/lsvm/build/$${p##*:}.so > /dev/null && node $(KIT)/scripts/spec-gen.mjs build/lsvm/build/$${p##*:}.so \
		$${p##*:} > AmmSpec/Built/$${p##*:}.lean; done
	$(LAKE) build Spec

AUTO = Examples.Noop:noop Examples.Counter:counter Examples.HashCheck:hashcheck Examples.Vault:vault \
	RefProgs.CallTest:calltest RefProgs.MulDivTest:muldivtest RefProgs.ZeroTest:zerotest \
	RefProgs.WalkTest:walktest
autoproof:
	$(LAKE) build Examples RefProgs
	mkdir -p build/lsvm/build AmmSpec/Auto
	for p in $(AUTO); do m=$${p%%:*}; n=$${p##*:}; $(LAKE) exe lean-svm build $$m $$m.entrypoint \
		-o build/lsvm/build/$$n.so > /dev/null && node $(KIT)/scripts/spec-gen.mjs build/lsvm/build/$$n.so $$n > AmmSpec/Built/$$n.lean \
		&& BUILT_DIR=AmmSpec/Built node $(KIT)/scripts/proof-gen.mjs $$n $$m $$m > AmmSpec/Auto/$$n.lean || exit 1; done
	$(LAKE) build $(foreach p,$(AUTO),AmmSpec.Auto.$(lastword $(subst :, ,$(p))))

spec-check: refine-ex
	$(LAKE) build spec-image
	RUNNER=spec-image scripts/refine-ex.sh build/lsvm/cases $(IMAGE)
	RUNNER=spec-image scripts/refine-ex.sh build/lsvm/mutated $(IMAGE)
	REFINE=spec-image scripts/refine.sh build/refine/cases $(IMAGE)

.PHONY: test audit witness proofs refine refine-ex onchain built-words verify-image web proven autoproof spec-check
