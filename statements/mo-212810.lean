import Mathlib
/-! # Hochschild Cohomology of the Quantum Torus
https://mathoverflow.net/questions/212810 -/
namespace OMA.S_mo_212810
variable {K : Type} [Field K]
abbrev A (K : Type) [Zero K] := (ℤ × ℤ) →₀ K
noncomputable def lx (n : ℤ) (a : A K) : A K := a.sum fun u c => Finsupp.single (u.1+n,u.2) c
noncomputable def rx (q : K) (n : ℤ) (a : A K) : A K := a.sum fun u c => Finsupp.single (u.1+n,u.2) (c*q^(-n*u.2))
noncomputable def ly (q : K) (a : A K) : A K := a.sum fun u c => Finsupp.single (u.1,u.2+1) (c*q^(-u.1))
noncomputable def ry (a : A K) : A K := a.sum fun u c => Finsupp.single (u.1,u.2+1) c
noncomputable def d1 (q : K) (t : A K × A K × A K) : A K × A K × A K × A K :=
 let (a,b,c) := t
 (-lx 1 a + q • rx q 1 a + q • ly q b - ry b, -lx (-1) a + q⁻¹ • rx q (-1) a + q⁻¹ • ly q c - ry c, lx (-1) b + rx q 1 c, rx q (-1) b + lx 1 c)
noncomputable def d2 (q : K) (t : A K × A K × A K × A K) : A K × A K × A K × A K :=
 let (a,b,c,d) := t
 (-lx (-1) a - q • rx q 1 b + ly q c - ry c, -(q⁻¹ • rx q (-1) a) - lx 1 b + ly q d - ry d, lx 1 c - rx q 1 d, -ry c + ly q d)
/-- Necessary complex condition for the proposed degree-two quotient. -/
theorem main : ∀ (K : Type) [Field K] (q : K), q ≠ 0 → (∀ n : ℕ, 0 < n → q^n ≠ 1) → ∀ t, d2 q (d1 q t) = 0 := by sorry
end OMA.S_mo_212810
