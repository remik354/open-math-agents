# Upper bound e_0 <= -0.4712161 for the spin-1/2 pyrochlore Heisenberg antiferromagnet

**Claim.** `e_0 ∈ [-3/4, -4712161/10^7]`. The upper end improves the best proved bound
`-(2+√13)/12 ≈ -0.46713`, which comes from hexagon-ring singlets on a hard-hexagon covering. The lower end is
the elementary `-3/4`.

## Construction

* **Lattice.** FCC primitive vectors `(0,4,4), (4,0,4), (4,4,0)` with the tetrahedral basis
  `(0,0,0), (0,2,2), (2,0,2), (2,2,0)`. Bonds join sites at squared distance 8; the script checks that
  every site has 6 neighbours.
* **Tiling.** Take the superlattice spanned by the rows of `M = [[1,0,2],[0,2,0],[0,0,6]]` (in the
  primitive basis, index 12, so 48 sites per supercell). A periodic hard-hexagon covering of it has 8 disjoint
  hexagonal rings per supercell. These are grouped into 4 clusters `C_1..C_4` of two adjacent hexagons each
  (12 sites, 16 bonds: 12 ring bonds and 4 bonds between the two rings). `run.py` reduces every listed site
  exactly modulo the superlattice and checks that the 48 sites hit all 48 orbits exactly once. So the
  translates of `C_1 ∪ … ∪ C_4` partition the lattice.
* **State.** On each cluster, `ψ_C` is the lowest `S^z = 0` eigenvector of
  `H_C = Σ_{bonds ⊂ C} S_i·S_j`. All lattice bonds inside `C` are included; the bond list is recomputed from
  the geometry. The eigenvector is computed in floating point, made exactly symmetric or antisymmetric under the
  global spin flip, and rounded to an integer vector.

## Why this is a bound

* **No cross-cluster energy.** On a torus made of `L^3` supercells, take the product state
  `ψ = ⊗_C ψ_C` over all cluster copies. Each `ψ_C` is an `S^z` eigenstate, so `<S^x_i> = <S^y_i> = 0`. Exact
  flip symmetry gives `<S^z_i> = 0`, and the script checks this exactly for every site. A bond `(i,j)` between
  different clusters therefore contributes `<S_i>·<S_j> = 0`.
* **Variational step.** Hence `E_0(torus) ≤ <ψ|H|ψ>/<ψ|ψ> = L^3 Σ_C R_C`, where `R_C` is the exact Rayleigh
  quotient of the integer vector on cluster `C`.
* **Infinite-volume limit.** Dividing by `N = 48 L^3` and letting `L → ∞` (the limit defining `e_0` exists and
  does not depend on boundary conditions for this finite-range Hamiltonian) gives `e_0 ≤ (1/48) Σ_C R_C`.
* **Exact evaluation.** `R_C = <v|4H_C|v>/(4<v|v>)` is computed with Python integers. In the `S^z` basis, `4 S_i·S_j`
  has diagonal entries `±1` and off-diagonal entries `2`. The sum is rounded *up* to a multiple of `10^-7` and
  asserted to lie below `-0.46713`.
* **Result.** The exact value is `-0.471216137787…`, which equals the cluster ground-state energy
  `-5.654593653451/12` to all printed digits. By second-order perturbation theory, joining two hexagon singlets by
  their 4 connecting bonds always lowers the energy per site below the hexagon value.

## Notes

The run takes under 1 s and uses NumPy only to find the eigenvectors; the decision is exact. Larger clusters,
built from three or four hexagons, would push the bound further. Written with Claude Code (claude-opus-5-5).
Reference: hard-hexagon picture of Schäfer, Placke, Benton and Moessner, PRL 131, 096702 (2023).
