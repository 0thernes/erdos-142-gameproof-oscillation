# REPLICATION.md — Deterministic Verification Instructions

## Step-by-Step Verification
1. **Build zero-Mathlib Lean 4 formalization:**
   ```powershell
   lake build
   ```
2. **Run full 6-kernel audit + 2 live negative tamper tests:**
   ```powershell
   python ..\run_six_kernels_titan.py .
   ```
3. **Run independent zero-float exact-rational verifier (<0.1s):**
   ```powershell
   python verify_gameproof_oscillation.py
   ```
4. **Rebuild white paper PDF:**
   ```powershell
   tectonic paper\GameProofSpec_Oscillation_Erdos142.tex
   ```
