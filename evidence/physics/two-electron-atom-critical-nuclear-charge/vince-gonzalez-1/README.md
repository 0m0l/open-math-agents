# Two-electron critical charge: certified upper bound Z_c ≤ 911029/1000000

## Claim

Z_c ∈ [1/2, 911029/1000000] = [0.5, 0.911029].

- **Lower end:** Lieb's bound N < 2Z + 1 (Lieb 1984).
- **Upper end:** a variational certificate. It improves the baseline upper end, 0.9111.

## Argument

Fix Z = 911029/1000000. `run.py` carries an explicit trial function

ψ = Σ c_ijk [ r1^i r2^j r12^k e^{−α r1 − β r2} + (r1 ↔ r2) ],

with these parameters:

- 560 terms, all with i + j + k ≤ 13;
- α = Z, β = 3/10;
- the coefficients c_ijk are integers divided by 10^30.

ψ lies in H¹(ℝ⁶): it is a finite combination of polynomial-times-exponential terms with positive exponents.

The program evaluates two quantities exactly, in rational arithmetic (`fractions.Fraction`, Python integers), with no floating point anywhere in the decision:

- the norm ⟨ψ, ψ⟩;
- the quadratic form ⟨ψ, H_Z ψ⟩ = ½‖∇ψ‖² + ⟨ψ, (−Z/r1 − Z/r2 + 1/r12) ψ⟩.

How the integrals are computed:

- **Kinetic term:** gradient form, written in the variables (r1, r2, r12) for S states. This includes the cross terms ∂ψ/∂r_i · ∂ψ/∂r12 · (r_i² − r_j² + r12²)/(r_i r12).
- **Every integral** reduces, up to a common factor 8π² that cancels, to ∫∫∫ r1^p r2^q r12^s e^{−a r1 − b r2} r1 r2 r12 dr1 dr2 dr12 over the triangle |r1 − r2| ≤ r12 ≤ r1 + r2. That integral has a closed form, a finite sum of factorials over powers of a, b and a + b.

**Decision rule:** if ⟨ψ, H_Z ψ⟩ < −(Z²/2) ⟨ψ, ψ⟩, then inf σ(H_Z) < −Z²/2 by the min-max principle. So H_Z binds two electrons, and by the definition of Z_c (and monotonicity of binding in Z) Z_c ≤ Z.

`run.py` prints `{"interval": ["1/2", "911029/1000000"]}` only when the strict inequality holds. Otherwise it prints the trivial `["1/2", "1"]`.

## Result

E = ⟨ψ,Hψ⟩/⟨ψ,ψ⟩ = −0.4149869934… against the threshold −Z²/2 = −0.4149869194…, a margin of 7.4 × 10⁻⁸.

## Checks

- **Two independent code paths agree to 10 digits.** One assembles the full overlap and Hamiltonian matrices; the other is the direct functional in `run.py`.
- **Helium (Z = 2):** 13 terms give −2.903627, above the known −2.903724, as an upper bound must.
- **H⁻ (Z = 1):** 22 terms give −0.527651, above the known −0.527751.
- **Control at Z = 91/100, below the true Z_c:** the same pipeline (286 terms) gives E above threshold. `run.py` then refuses and prints `["1/2", "1"]`.

## Running it

- Standard library only, single file.
- About 2 minutes on one desktop core.

## References

- E. H. Lieb, Phys. Rev. A 29, 3018 (1984): N < 2Z + 1.
- C. S. Estienne, M. Busuttil, A. Moini, G. W. F. Drake, Phys. Rev. Lett. 112, 173001 (2014): Z_c ≈ 0.911028224077.
- E. A. Hylleraas, Z. Phys. 54, 347 (1929).
