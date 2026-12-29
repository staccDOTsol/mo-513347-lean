# Changelog

## 2026-12-29T14:26:00Z

- Initial release of `mo-513347-lean`.
- Added `MO513347.lean` (`588` lines, `25,595` bytes, SHA256 `9067748fbcd63e6834a3b33cec03023f2ea79b3aa17d6fb3ee05987a7a75c067`): standalone zero-import Lean `4.37.1` proof of self-contained Fermat's Little Theorem and exact mod-8 rigidity for both `p` and every prime divisor of the reduced denominator `d` in `a^4 + b^4 = p * d^4` (`formal-conjectures#12852` / `MO/513347`).
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all exported theorems strictly within `[propext, Classical.choice, Quot.sound]`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
