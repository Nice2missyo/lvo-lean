# LVO-Retarget Formalization

This project contains Lean 4 formalization of the LVO-Retarget algorithm, a bilevel optimization method for humanoid motion retargeting.

## Project Structure

```
lean/
├── MathProject/          # Main formalization library
│   ├── Basic.lean       # One-dimensional example
│   ├── Theory.lean      # ALM convergence theory
│   ├── ModelError.lean  # Model error bounds
│   ├── ShiftGeometry.lean     # Shift set geometry
│   ├── ValueStability.lean    # Value stability
│   ├── TaylorError.lean       # Taylor error estimates
│   ├── FixedModel.lean        # Fixed model theory
│   ├── PaperModel.lean        # Paper-specific models
│   ├── PaperValue.lean        # Paper value functions
│   ├── PaperTracking.lean     # Tracking convergence
│   ├── PaperRates.lean        # Convergence rates
│   ├── PaperSmoothness.lean   # Smoothness properties
│   ├── PaperStationarity.lean # Stationarity results
│   ├── PaperGeometry.lean     # Geometry lemmas
│   ├── PaperC11.lean          # C^{1,1} estimates
│   ├── Complete.lean          # Complete space results
│   └── Verify.lean            # Verification file
├── MathProject.lean     # Library entry point
├── lakefile.toml        # Lake configuration
└── lean-toolchain       # Lean version
```

## Usage

Build the project:
```bash
lake build
```

Run verification:
```bash
lake build MathProject.Verify
```

## Theorems Formalized

- **Lemma 1**: Model error bounds (C_Θ, C_Φ)
- **Lemma 2**: Frank-Wolfe gap properties
- **Theorem 1**: ALM convergence (O(N^{-1/2}) rate)
- **Theorem 2**: Outer loop convergence (Clarke stationarity)
- **Lemma 3-4**: Acceptance sequence finiteness

## Requirements

- Lean 4.34.0
- mathlib
