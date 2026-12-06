// Where the program lives and where the page reads from. `program/scripts/deploy.sh` fills in `program`.
// Nothing here is secret: it is served to every visitor.
window.LAUNCHPAD = {
  program: "", // the launchpad program's address, set at deploy
  api: "", // the backend (server/): pools, token search, the RPC relay. Empty: the page reads the chain itself
  rpc: "/api/rpc", // used only without a backend
  cluster: "mainnet-beta",
  source: "https://github.com/gatherdotfan/launchpad",
};
