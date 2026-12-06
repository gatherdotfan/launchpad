// The theme chosen last, before the page is drawn (a file of its own: the page's CSP runs no inline script).
try { const t = localStorage.getItem('theme'); if (t) document.documentElement.dataset.theme = t; } catch (e) {}
