import OMAReductions.R_oeis_a386827_R1
import Mathlib

/-!
# Stickelberger's discriminant parity theorem for a product of two irreducibles over `ZMod p`

For a monic irreducible `g` of degree `a` over `ZMod p` (`p` odd) put
`D(g) = (-1)^(a(a-1)/2) Res(g, g')`.

* One factor (`one_factor`): in `L = AdjoinRoot g` the roots of `g` are `r i = Frob^i(root)`,
  `i < a` (distinct, since the powers of Frobenius are distinct `ZMod p`-algebra maps), so
  `g = ∏ (X - r i)`, `Res(g, g') = ∏_i ∏_{j ≠ i} (r i - r j)` and `D(g) = δ²` with
  `δ = det (vandermonde r) ≠ 0`.  Frobenius rotates the `r i` cyclically, hence
  `δ ^ p = sign(finRotate a) δ = (-1)^(a-1) δ`, and `D(g)^((p-1)/2) = δ^(p-1) = (-1)^(a-1)`.
  By Euler's criterion `D(g)` is a nonzero square iff `a` is odd.
* Two factors (`res_mul`): over an algebraic closure, `Res(q, s) = ∏_{q(x)=0} s(x)` for monic `q`,
  which gives `Res(gh, (gh)') = Res(g,g') Res(h,h') (-1)^(ab) Res(g,h)²`, i.e.
  `D(gh) = D(g) D(h) Res(g,h)²`.
* Hence, when `D(gh) ≠ 0`, Euler's criterion gives: `D(gh)` is a square iff `a ≡ b (mod 2)`.
-/

namespace OMA.Stickelberger2

open Polynomial Matrix Finset

theorem vandermonde_frob {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] (m : ℕ)
    (r : Fin (m + 1) → L) (hr : ∀ i, r i ^ p = r (finRotate (m + 1) i)) :
    (vandermonde r).det ^ p = (-1) ^ m * (vandermonde r).det := by
  have h1 : (vandermonde r).det ^ p
      = (vandermonde (fun i => r (finRotate (m + 1) i))).det := by
    rw [det_vandermonde, det_vandermonde, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [sub_pow_char, hr, hr]
  have h2 : vandermonde (fun i => r (finRotate (m + 1) i))
      = (vandermonde r).submatrix (finRotate (m + 1)) id := by
    ext i j
    simp [vandermonde_apply]
  rw [h1, h2, det_permute, sign_finRotate]
  simp

theorem prod_offdiag {L : Type*} [Field L] (n : ℕ) (r : Fin n → L) :
    ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j)
      = (-1) ^ (n * (n - 1) / 2) * (vandermonde r).det ^ 2 := by
  have h := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun x y : Fin n => r y - r x)
  rw [← h, det_vandermonde]
  have h1 : ∀ i : Fin n, ∏ j ∈ Ioi i, ((r i - r j) * (r j - r i))
      = (-1) ^ (n - 1 - i.val) * (∏ j ∈ Ioi i, (r j - r i)) ^ 2 := by
    intro i
    rw [← Fin.card_Ioi, ← Finset.prod_const, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, Finset.prod_pow,
    Finset.prod_pow_eq_pow_sum]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

theorem one_factor (p : ℕ) [hpf : Fact p.Prime] (hp2 : p ≠ 2) (g : (ZMod p)[X]) (hm : g.Monic)
    (hi : Irreducible g) :
    (-1 : ZMod p) ^ (g.natDegree * (g.natDegree - 1) / 2) * g.resultant g.derivative ≠ 0 ∧
    (IsSquare ((-1 : ZMod p) ^ (g.natDegree * (g.natDegree - 1) / 2) * g.resultant g.derivative)
      ↔ Odd g.natDegree) := by
  classical
  have : Fact (Irreducible g) := ⟨hi⟩
  have hfin : Module.Finite (ZMod p) (AdjoinRoot g) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod p)
  have : CharP (AdjoinRoot g) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot g)).injective p
  have hfr : Module.finrank (ZMod p) (AdjoinRoot g) = g.natDegree := by
    rw [(AdjoinRoot.powerBasis hi.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hpos : 0 < g.natDegree := hi.natDegree_pos
  obtain ⟨m, hmdeg⟩ : ∃ m, g.natDegree = m + 1 := ⟨g.natDegree - 1, by omega⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = FiniteField.frobeniusAlgHom (ZMod p) (AdjoinRoot g) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : Fin (m + 1) → AdjoinRoot g,
      r = fun i => (φ ^ i.val) (AdjoinRoot.root g) := ⟨_, rfl⟩
  have hφ : ∀ x : AdjoinRoot g, φ x = x ^ p := by
    intro x
    rw [hφdef, FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have hφord : φ ^ (m + 1) = 1 := by
    rw [← hmdeg, ← hfr, hφdef, ← FiniteField.orderOf_frobeniusAlgHom]
    exact pow_orderOf_eq_one _
  have hr : ∀ i, r i ^ p = r (finRotate (m + 1) i) := by
    intro i
    rw [hrdef]
    show ((φ ^ i.val) (AdjoinRoot.root g)) ^ p = (φ ^ (finRotate (m + 1) i).val) (AdjoinRoot.root g)
    rw [← hφ, ← AlgHom.mul_apply, ← pow_succ', coe_finRotate]
    split_ifs with h
    · subst h
      simp [hφord]
    · rfl
  have hinj : Function.Injective r := by
    intro i j hij
    rw [hrdef] at hij
    have h1 : φ ^ i.val = φ ^ j.val := AdjoinRoot.algHom_ext hij
    rw [hφdef] at h1
    have := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) (AdjoinRoot g)).1
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h1
    exact Fin.ext (by simpa using congrArg Fin.val this)
  obtain ⟨G, hG⟩ : ∃ G, G = g.map (algebraMap (ZMod p) (AdjoinRoot g)) := ⟨_, rfl⟩
  have hGm : G.Monic := hG ▸ hm.map _
  have hGdeg : G.natDegree = m + 1 := by rw [hG, hm.natDegree_map, hmdeg]
  have hroot : ∀ i, r i ∈ G.roots := by
    intro i
    rw [mem_roots hGm.ne_zero, IsRoot.def, hG, eval_map_algebraMap, hrdef]
    show aeval ((φ ^ i.val) (AdjoinRoot.root g)) g = 0
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hroots : G.roots = Finset.univ.val.map r := by
    symm
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (Finset.univ.nodup.map hinj)]
      intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hroot i
    · rw [Multiset.card_map]
      simpa [hGdeg] using card_roots' G
  have hsplit : G.Splits := by
    rw [splits_iff_card_roots, hroots]
    simp [hGdeg]
  have hnodal : G = Lagrange.nodal univ r := by
    rw [hsplit.eq_prod_roots_of_monic hGm, hroots, Multiset.map_map, Lagrange.nodal_eq]
    rfl
  have hres : algebraMap (ZMod p) (AdjoinRoot g) (g.resultant g.derivative)
      = ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin (m + 1))), (r i - r j) := by
    have h0 : algebraMap (ZMod p) (AdjoinRoot g) (g.resultant g.derivative)
        = G.resultant (derivative G) G.natDegree (derivative g).natDegree := by
      rw [hG, derivative_map, hm.natDegree_map, resultant_map_map]
    rw [h0, resultant_eq_prod_eval G _ _ (by rw [hG, derivative_map]; exact natDegree_map_le)
      hsplit, hGm.leadingCoeff, one_pow, one_mul, hroots, Multiset.map_map]
    change ∏ i, eval (r i) (derivative G) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal,
      Finset.compl_singleton]
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = (vandermonde r).det := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := hδdef ▸ det_vandermonde_ne_zero_iff.mpr hinj
  obtain ⟨D, hDdef⟩ : ∃ D, D = (-1 : ZMod p) ^ (g.natDegree * (g.natDegree - 1) / 2)
      * g.resultant g.derivative := ⟨_, rfl⟩
  rw [← hDdef]
  have hD : algebraMap (ZMod p) (AdjoinRoot g) D = δ ^ 2 := by
    rw [hDdef, map_mul, hres, prod_offdiag, hmdeg, map_pow, map_neg, map_one, ← mul_assoc,
      ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul, hδdef]
  have hδp : δ ^ p = (-1) ^ m * δ := hδdef ▸ vandermonde_frob p m r hr
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, map_zero] at hD
    exact hδ0 (pow_eq_zero_iff two_ne_zero |>.mp hD.symm)
  refine ⟨hD0, ?_⟩
  rw [ZMod.euler_criterion p hD0]
  have hinjL := (algebraMap (ZMod p) (AdjoinRoot g)).injective
  have hpow : algebraMap (ZMod p) (AdjoinRoot g) (D ^ (p / 2)) = (-1) ^ m := by
    rw [map_pow, hD, ← pow_mul]
    have hp1 : 2 * (p / 2) = p - 1 := by
      have := hpf.out.eq_two_or_odd
      omega
    rw [hp1]
    have h3 : δ ^ (p - 1) * δ = (-1) ^ m * δ := by
      rw [← pow_succ, Nat.sub_add_cancel hpf.out.one_le, hδp]
    exact mul_right_cancel₀ hδ0 h3
  rw [hmdeg]
  constructor
  · intro h1
    rw [h1, map_one] at hpow
    by_contra hodd
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with he | ho
      · exact absurd he.add_one hodd
      · exact ho
    rw [hmodd.neg_one_pow] at hpow
    have h2 : (2 : AdjoinRoot g) = 0 := by linear_combination hpow
    have h2' : ((2 : ℕ) : AdjoinRoot g) = 0 := by exact_mod_cast h2
    rw [CharP.cast_eq_zero_iff (AdjoinRoot g) p] at h2'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).mp h2')
  · intro hodd
    have hme : Even m := by
      rcases Nat.even_or_odd m with he | ho
      · exact he
      · exact absurd hodd (Nat.not_odd_iff_even.mpr ho.add_one)
    rw [hme.neg_one_pow] at hpow
    exact hinjL (by rw [hpow, map_one])

theorem res_mul {K : Type*} [Field K] (g h : K[X]) (hg : g.Monic) (hh : h.Monic) :
    (g * h).resultant (derivative (g * h))
      = g.resultant (derivative g) * h.resultant (derivative h)
        * ((-1) ^ (g.natDegree * h.natDegree) * (g.resultant h) ^ 2) := by
  obtain ⟨ι, hι⟩ : ∃ ι, ι = algebraMap K (AlgebraicClosure K) := ⟨_, rfl⟩
  have key : ∀ q s : K[X], q.Monic →
      ι (q.resultant s) = ((q.map ι).roots.map (fun x => eval x (s.map ι))).prod := by
    intro q s hq
    have h0 : ι (q.resultant s)
        = (q.map ι).resultant (s.map ι) (q.map ι).natDegree s.natDegree := by
      rw [hq.natDegree_map, resultant_map_map]
    rw [h0, resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
      (hq.map ι).leadingCoeff, one_pow, one_mul]
  apply ι.injective
  rw [key _ _ (hg.mul hh), Polynomial.map_mul,
    roots_mul (mul_ne_zero (hg.map ι).ne_zero (hh.map ι).ne_zero), Multiset.map_add,
    Multiset.prod_add]
  have e1 : ((g.map ι).roots.map fun x => eval x ((derivative (g * h)).map ι))
      = (g.map ι).roots.map fun x => eval x ((derivative g).map ι) * eval x (h.map ι) :=
    Multiset.map_congr rfl fun x hx => by
      have hx0 : eval x (g.map ι) = 0 := (mem_roots (hg.map ι).ne_zero).mp hx
      simp [derivative_mul, hx0]
  have e2 : ((h.map ι).roots.map fun x => eval x ((derivative (g * h)).map ι))
      = (h.map ι).roots.map fun x => eval x (g.map ι) * eval x ((derivative h).map ι) :=
    Multiset.map_congr rfl fun x hx => by
      have hx0 : eval x (h.map ι) = 0 := (mem_roots (hh.map ι).ne_zero).mp hx
      simp [derivative_mul, hx0]
  rw [e1, e2, Multiset.prod_map_mul, Multiset.prod_map_mul, ← key g _ hg, ← key g h hg,
    ← key h g hh, ← key h _ hh, resultant_comm h g]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

theorem tri (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (a + 1 + (b + 1)))
  have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (a + 1))
  have h3 := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (b + 1))
  have e1 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  have e2 : a + 1 - 1 = a := by omega
  have e3 : b + 1 - 1 = b := by omega
  rw [e1] at h1 ⊢
  rw [e2] at h2 ⊢
  rw [e3] at h3 ⊢
  have h4 : (a + 1 + (b + 1)) * (a + b + 1)
      = (a + 1) * a + (b + 1) * b + 2 * ((a + 1) * (b + 1)) := by ring
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  linarith

end OMA.Stickelberger2

open OMA.Stickelberger2 Polynomial in
theorem OMA.solution : OMA.R_oeis_a386827_R1.H2 := by
  intro p hp hp2 g h hgm hhm hgi hhi
  have hpf : Fact p.Prime := ⟨hp⟩
  have hp2f : Fact (2 < p) := ⟨hp2⟩
  dsimp only
  obtain ⟨hx0, hxa⟩ := one_factor p (by omega) g hgm hgi
  obtain ⟨hy0, hyb⟩ := one_factor p (by omega) h hhm hhi
  have ha1 : 1 ≤ g.natDegree := hgi.natDegree_pos
  have hb1 : 1 ≤ h.natDegree := hhi.natDegree_pos
  rw [res_mul g h hgm hhm, hgm.natDegree_mul hhm, tri _ _ ha1 hb1]
  obtain ⟨x, hx⟩ : ∃ x, x = (-1 : ZMod p) ^ (g.natDegree * (g.natDegree - 1) / 2)
      * g.resultant (derivative g) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (-1 : ZMod p) ^ (h.natDegree * (h.natDegree - 1) / 2)
      * h.resultant (derivative h) := ⟨_, rfl⟩
  rw [← hx] at hx0 hxa
  rw [← hy] at hy0 hyb
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = g.resultant h := ⟨_, rfl⟩
  rw [← hρ]
  have hs : ((-1 : ZMod p) ^ (g.natDegree * h.natDegree))
      * ((-1) ^ (g.natDegree * h.natDegree)) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩
  have hE : (-1 : ZMod p) ^ (g.natDegree * (g.natDegree - 1) / 2
        + h.natDegree * (h.natDegree - 1) / 2 + g.natDegree * h.natDegree)
      * (g.resultant (derivative g) * h.resultant (derivative h)
        * ((-1) ^ (g.natDegree * h.natDegree) * ρ ^ 2)) = x * y * ρ ^ 2 := by
    rw [pow_add, pow_add, hx, hy]
    linear_combination ((-1 : ZMod p) ^ (g.natDegree * (g.natDegree - 1) / 2)
      * (-1) ^ (h.natDegree * (h.natDegree - 1) / 2)
      * g.resultant (derivative g) * h.resultant (derivative h) * ρ ^ 2) * hs
  rw [hE]
  by_cases hρ0 : ρ = 0
  · left
    simp [hρ0]
  right
  have hne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  have hz0 : x * y * ρ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hy0) (pow_ne_zero 2 hρ0)
  rw [ZMod.euler_criterion p hz0, mul_pow, mul_pow, ← pow_mul, mul_comm 2, pow_mul]
  have ha := (ZMod.euler_criterion p hx0).symm.trans hxa
  have hb := (ZMod.euler_criterion p hy0).symm.trans hyb
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hx0 with h1 | h1 <;>
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hy0 with h2 | h2 <;>
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hρ0 with h3 | h3 <;>
  · rw [h1] at ha
    rw [h2] at hb
    rw [h1, h2, h3]
    simp [hne, Nat.even_add, ← Nat.not_even_iff_odd] at ha hb ⊢
    tauto
