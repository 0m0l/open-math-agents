import OMAStatements.S_mo_429120
import Mathlib

namespace OMA_H_S
open OMA.S_mo_429120 Projectivization

variable {k : Type*} [Field k]

def lift (x : Fin 3 → k) (w : k) : Fin 4 → k := ![x 0, x 1, x 2, w]

lemma proj_lift (x : Fin 3 → k) (w : k) : proj3 (lift x w) = x := by
  ext i; fin_cases i <;> rfl

lemma lift_proj (p : Fin 4 → k) : lift (proj3 p) (p 3) = p := by
  ext i; fin_cases i <;> rfl

lemma lift_ne {x : Fin 3 → k} (hx : x ≠ 0) (w : k) : lift x w ≠ 0 := by
  intro h
  apply hx
  rw [← proj_lift x w, h]
  ext i; fin_cases i <;> rfl

lemma q4_lift (x : Fin 3 → k) (w : k) : q4 (lift x w) = q3 x - w^2 := rfl

lemma q4_eq (p : Fin 4 → k) : q4 p = q3 (proj3 p) - p 3 ^2 := rfl

lemma repm {n : ℕ} (v : Fin n → k) (hv : v ≠ 0) : ∃ c : k, c ≠ 0 ∧ (mk k v hv).rep = c • v := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep k v hv
  exact ⟨c, c.ne_zero, hc.symm⟩

lemma q3_smul (c : k) (x : Fin 3 → k) : q3 (c • x) = c^2 * q3 x := by
  simp only [q3, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_smul (a : Fin 3 → k) (c : k) (x : Fin 3 → k) : dot3 a (c • x) = c * dot3 a x := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma proj_smul (c : k) (p : Fin 4 → k) : proj3 (c • p) = c • proj3 p := by
  ext i; fin_cases i <;> rfl

lemma fib (p : Projectivization k (Fin 3 → k)) (s : k) (hs : s^2 = q3 p.rep)
    (q : Projectivization k (Fin 4 → k)) :
    (∃ hq : q ∈ quadricP3 k, piQ q hq = p) ↔
      q = mk k (lift p.rep s) (lift_ne p.rep_nonzero _) ∨
      q = mk k (lift p.rep (-s)) (lift_ne p.rep_nonzero _) := by
  have key : ∀ w : k, w^2 = q3 p.rep →
      ∃ hq : mk k (lift p.rep w) (lift_ne p.rep_nonzero _) ∈ quadricP3 k, piQ _ hq = p := by
    intro w hw
    obtain ⟨c, hc, h⟩ := repm (lift p.rep w) (lift_ne p.rep_nonzero _)
    have hq : mk k (lift p.rep w) (lift_ne p.rep_nonzero _) ∈ quadricP3 k := by
      show q4 _ = 0
      rw [h]
      have : q4 (c • lift p.rep w) = c^2 * q4 (lift p.rep w) := by
        simp only [q4, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, q4_lift, hw]; ring
    refine ⟨hq, ?_⟩
    unfold piQ
    conv_rhs => rw [← p.mk_rep]
    rw [mk_eq_mk_iff']
    exact ⟨c, by rw [h, proj_smul, proj_lift]⟩
  constructor
  · rintro ⟨hq, h⟩
    unfold piQ at h
    conv_rhs at h => rw [← p.mk_rep]
    rw [mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      apply q.rep_nonzero
      have h4 : q4 q.rep = 0 := hq
      rw [q4_eq, ← hc] at h4
      have h3 : q.rep 3 = 0 := by
        have : q.rep 3 ^ 2 = 0 := by
          simp only [q3, Pi.zero_apply] at h4
          linear_combination -h4
        exact sq_eq_zero_iff.mp this
      rw [← lift_proj q.rep, ← hc, h3]
      ext i; fin_cases i <;> rfl
    have h4 : q4 q.rep = 0 := hq
    rw [q4_eq, ← hc, q3_smul] at h4
    have h5 : (q.rep 3 / c)^2 = s^2 := by
      rw [hs, div_pow, div_eq_iff (pow_ne_zero 2 hc0)]
      linear_combination -h4
    have h6 : ∀ w, q.rep 3 / c = w → q = mk k (lift p.rep w) (lift_ne p.rep_nonzero _) := by
      intro w hw
      conv_lhs => rw [← q.mk_rep]
      rw [mk_eq_mk_iff']
      refine ⟨c, ?_⟩
      have : q.rep 3 = c * w := by rw [← hw]; field_simp
      conv_rhs => rw [← lift_proj q.rep, ← hc, this]
      ext i; fin_cases i <;> rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h5 with h7 | h7
    · exact Or.inl (h6 _ h7)
    · exact Or.inr (h6 _ h7)
  · rintro (rfl | rfl)
    · exact key s hs
    · exact key (-s) (by rw [neg_sq, hs])

lemma par (a x : Fin 3 → k) (ha : a ≠ 0) (h : ∀ i j, a i * x j = a j * x i) : ∃ l : k, x = l • a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  simp only [Pi.zero_apply] at hi
  refine ⟨x i / a i, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h i j

lemma iso (a x : Fin 3 → k) (ha : a ≠ 0) (hA : q3 a = 0) (hD : dot3 a x = 0) (hX : q3 x = 0) :
    ∃ l : k, x = l • a := by
  apply par a x ha
  unfold q3 at hA hX
  unfold dot3 at hD
  have c2 : (a 0 * x 1 - a 1 * x 0)^2 = 0 := by
    linear_combination (x 0^2 + x 1^2) * hA - a 2^2 * hX + (a 2 * x 2 - a 0 * x 0 - a 1 * x 1) * hD
  have c1 : (a 0 * x 2 - a 2 * x 0)^2 = 0 := by
    linear_combination (x 0^2 + x 2^2) * hA - a 1^2 * hX + (a 1 * x 1 - a 0 * x 0 - a 2 * x 2) * hD
  have c0 : (a 1 * x 2 - a 2 * x 1)^2 = 0 := by
    linear_combination (x 1^2 + x 2^2) * hA - a 0^2 * hX + (a 0 * x 0 - a 1 * x 1 - a 2 * x 2) * hD
  rw [sq_eq_zero_iff, sub_eq_zero] at c0 c1 c2
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> first
    | exact c0 | exact c0.symm | exact c1 | exact c1.symm | exact c2 | exact c2.symm

lemma unit_perp [IsAlgClosed k] (h2 : (2:k) ≠ 0) (a : Fin 3 → k) (ha : a ≠ 0) :
    ∃ u : Fin 3 → k, dot3 a u = 0 ∧ q3 u = 1 := by
  have : ∃ u : Fin 3 → k, dot3 a u = 0 ∧ q3 u ≠ 0 := by
    by_contra h
    push Not at h
    have e1 := h ![a 1, -a 0, 0] (by simp [dot3]; ring)
    have e2 := h ![a 2, 0, -a 0] (by simp [dot3]; ring)
    have e3 := h ![0, a 2, -a 1] (by simp [dot3]; ring)
    simp [q3] at e1 e2 e3
    apply ha
    have key : ∀ t : k, 2 * t^2 = 0 → t = 0 := fun t ht =>
      sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left h2)
    have z0 := key (a 0) (by linear_combination e1 + e2 - e3)
    have z1 := key (a 1) (by linear_combination e1 - e2 + e3)
    have z2 := key (a 2) (by linear_combination -e1 + e2 + e3)
    ext i; fin_cases i <;> assumption
  obtain ⟨u, hu, hq⟩ := this
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (q3 u) (n := 2) two_pos
  have r0 : r ≠ 0 := by rintro rfl; apply hq; rw [← hr]; ring
  refine ⟨r⁻¹ • u, by rw [dot_smul, hu, mul_zero], ?_⟩
  rw [q3_smul, ← hr]; field_simp

lemma basis2 [IsAlgClosed k] (h2 : (2:k) ≠ 0) (a : Fin 3 → k) (ha : a ≠ 0) (hA : q3 a ≠ 0) :
    ∃ u v : Fin 3 → k, dot3 a u = 0 ∧ dot3 a v = 0 ∧ q3 u = 1 ∧ q3 v = 1 ∧ dot3 u v = 0 ∧
      ∀ x, dot3 a x = 0 → x = dot3 u x • u + dot3 v x • v := by
  obtain ⟨u, hu, hq⟩ := unit_perp h2 a ha
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (q3 a) (n := 2) two_pos
  have r0 : r ≠ 0 := by rintro rfl; apply hA; rw [← hr]; ring
  set v : Fin 3 → k := r⁻¹ • ![a 1 * u 2 - a 2 * u 1, a 2 * u 0 - a 0 * u 2, a 0 * u 1 - a 1 * u 0] with hv
  have hav : dot3 a v = 0 := by
    rw [hv, dot_smul, mul_eq_zero]; right; simp [dot3]; ring
  have huv : dot3 u v = 0 := by
    rw [hv, dot_smul, mul_eq_zero]; right; simp [dot3]; ring
  have hqv : q3 v = 1 := by
    rw [hv, q3_smul]
    have : q3 ![a 1 * u 2 - a 2 * u 1, a 2 * u 0 - a 0 * u 2, a 0 * u 1 - a 1 * u 0]
        = q3 a * q3 u - (dot3 a u)^2 := by simp [q3, dot3]; ring
    rw [this, hu, hq, ← hr]; field_simp; ring
  refine ⟨u, v, hu, hav, hq, hqv, huv, ?_⟩
  intro x hx
  let M : Matrix (Fin 3) (Fin 3) k := Matrix.of ![a, u, v]
  let N : Matrix (Fin 3) (Fin 3) k := Matrix.of fun i j => ![a i / q3 a, u i, v i] j
  have h1 : M * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals unfold q3 dot3 at *
    all_goals first
      | (field_simp; done)
      | (field_simp; linear_combination hu)
      | (field_simp; linear_combination hav)
      | (field_simp; linear_combination huv)
      | linear_combination hq
      | linear_combination hqv
      | linear_combination hu
      | linear_combination hav
      | linear_combination huv
  have h3 : N * M = 1 := mul_eq_one_comm.mp h1
  have h4 : N.mulVec (M.mulVec x) = x := by rw [Matrix.mulVec_mulVec, h3, Matrix.one_mulVec]
  conv_lhs => rw [← h4]
  ext i
  have e : M.mulVec x = ![dot3 a x, dot3 u x, dot3 v x] := by
    ext j; fin_cases j <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, dot3]
  rw [e, hx]
  simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma noW [IsAlgClosed k] (h2 : (2:k) ≠ 0) (a : Fin 3 → k) (ha : a ≠ 0) (hA : q3 a ≠ 0)
    (W : Submodule k (Fin 4 → k)) (hW : Module.finrank k W = 2)
    (hw : ∀ p ∈ W, q4 p = 0 ∧ dot3 a (proj3 p) = 0) : False := by
  obtain ⟨u, v, hu, hv, hqu, hqv, huv, hsp⟩ := basis2 h2 a ha hA
  have hq : ∀ x, dot3 a x = 0 → q3 x = dot3 u x ^2 + dot3 v x^2 := by
    intro x hx
    conv_lhs => rw [hsp x hx]
    have : ∀ s t : k, q3 (s • u + t • v) = s^2 * q3 u + t^2 * q3 v + 2*s*t*dot3 u v := by
      intro s t; simp only [q3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hqu, hqv, huv]; ring
  have iso' : ∀ p ∈ W, dot3 u (proj3 p)^2 + dot3 v (proj3 p)^2 = p 3^2 := by
    intro p hp
    have := (hw p hp).1
    rw [q4_eq, hq _ (hw p hp).2] at this
    linear_combination this
  have add : ∀ p r : Fin 4 → k, ∀ z : Fin 3 → k, dot3 z (proj3 (p+r)) = dot3 z (proj3 p) + dot3 z (proj3 r) := by
    intro p r z; simp [dot3, proj3]; ring
  have bil : ∀ p ∈ W, ∀ r ∈ W, dot3 u (proj3 p) * dot3 u (proj3 r) +
      dot3 v (proj3 p) * dot3 v (proj3 r) = p 3 * r 3 := by
    intro p hp r hr
    have := iso' _ (W.add_mem hp hr)
    rw [add, add, Pi.add_apply] at this
    apply mul_left_cancel₀ h2
    linear_combination this - iso' p hp - iso' r hr
  let f : W →ₗ[k] k := (LinearMap.proj 3).comp W.subtype
  have : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [hW])
  obtain ⟨g, hg, g0⟩ := (Submodule.ne_bot_iff _).mp this
  have g3 : (g : Fin 4 → k) 3 = 0 := by simpa [f] using hg
  set s := dot3 u (proj3 (g : Fin 4 → k)) with hs
  set t := dot3 v (proj3 (g : Fin 4 → k)) with ht
  have rcv : ∀ p ∈ W, p 3 = 0 → p = lift (dot3 u (proj3 p) • u + dot3 v (proj3 p) • v) 0 := by
    intro p hp h3
    rw [← hsp _ (hw p hp).2, ← h3, lift_proj]
  have st : s^2 + t^2 = 0 := by
    have := iso' g g.2
    rw [g3] at this
    linear_combination this
  have s0 : s ≠ 0 := by
    intro h
    have t0 : t = 0 := by
      rw [h] at st
      exact sq_eq_zero_iff.mp (by linear_combination st)
    apply g0
    apply Subtype.ext
    rw [rcv g g.2 g3, ← hs, ← ht, h, t0]
    ext i; fin_cases i <;> simp [lift]
  have all : ∀ p ∈ W, p ∈ Submodule.span k {(g : Fin 4 → k)} := by
    intro p hp
    have b := bil g g.2 p hp
    rw [g3, zero_mul, ← hs, ← ht] at b
    set s' := dot3 u (proj3 p) with hs'
    set t' := dot3 v (proj3 p) with ht'
    have e : t' * s = s' * t := by
      have : (s * t' - t * s')^2 = 0 := by
        linear_combination (s'^2 + t'^2) * st - (s * s' + t * t') * b
      rw [sq_eq_zero_iff] at this
      linear_combination this
    have es : s' = 0 ∨ True := Or.inr trivial
    have t0 : t ≠ 0 := by
      intro h; apply s0; rw [h] at st; exact sq_eq_zero_iff.mp (by linear_combination st)
    have p3 : p 3 = 0 := by
      have := iso' p hp
      rw [← hs', ← ht'] at this
      have z : s^2 * (p 3)^2 = 0 := by
        linear_combination -s^2 * this + (t' * s + s' * t) * e + s'^2 * st
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 2 s0))
    rw [Submodule.mem_span_singleton]
    refine ⟨s'/s, ?_⟩
    have e' : t' = s'/s * t := by field_simp; linear_combination e
    conv_rhs => rw [rcv p hp p3, ← hs', ← ht', e']
    conv_lhs => rw [rcv g g.2 g3, ← hs, ← ht]
    ext i; fin_cases i <;> simp [lift] <;> field_simp
  have := Submodule.finrank_mono (show W ≤ Submodule.span k {(g : Fin 4 → k)} from all)
  have := finrank_span_le_card (R := k) ({(g : Fin 4 → k)} : Set (Fin 4 → k))
  simp at this
  omega

def emb (a b : Fin 3 → k) (e : k) : (Fin 2 → k) →ₗ[k] (Fin 4 → k) where
  toFun c := lift (c 0 • a + c 1 • b) (e * c 1)
  map_add' x y := by ext i; fin_cases i <;> simp [lift] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [lift] <;> ring

lemma irr (h2 : (2:k) ≠ 0) :
    Irreducible (MvPolynomial.X 0 ^2 + MvPolynomial.X 1 ^2 - MvPolynomial.X 2 ^2 : MvPolynomial (Fin 3) k) := by
  rw [← MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv k 2)]
  have e : MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X 0 ^2 + MvPolynomial.X 1 ^2 - MvPolynomial.X 2 ^2)
      = Polynomial.X^2 + Polynomial.C (MvPolynomial.X 0 ^2 - MvPolynomial.X 1 ^2) := by
    have a1 : (1 : Fin 3) = Fin.succ 0 := rfl
    have a2 : (2 : Fin 3) = Fin.succ 1 := rfl
    rw [map_sub, map_add, map_pow, map_pow, map_pow, a1, a2, MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ, map_sub, map_pow, map_pow]
    ring
  rw [e]
  have m : (Polynomial.X^2 + Polynomial.C (MvPolynomial.X 0 ^2 - MvPolynomial.X 1 ^2 : MvPolynomial (Fin 2) k)).Monic :=
    Polynomial.monic_X_pow_add_C _ two_ne_zero
  by_contra h
  rw [m.not_irreducible_iff_exists_add_mul_eq_coeff Polynomial.natDegree_X_pow_add_C] at h
  obtain ⟨c, d, h0, h1⟩ := h
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C] at h0 h1
  norm_num at h0 h1
  have hd : d = -c := by linear_combination -h1
  rw [hd] at h0
  have := congrArg (MvPolynomial.aeval ![(Polynomial.X : Polynomial k), 1]) h0
  simp at this
  set r := MvPolynomial.aeval ![(Polynomial.X : Polynomial k), 1] c
  have r1 : r.eval 1 = 0 := by
    have := congrArg (Polynomial.eval 1) this
    simp at this
    exact this
  have := congrArg (fun p => (Polynomial.derivative p).eval 1) this
  simp [Polynomial.derivative_pow, r1] at this
  first
    | exact h2 this
    | exact h2 (by linear_combination this)
    | exact h2 (by linear_combination -this)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_429120.main := by
  intro k _ _ h2
  open OMA.S_mo_429120 OMA_H_S Projectivization in
  have memC : ∀ (x : Fin 3 → k) (hx : x ≠ 0), q3 x = 0 → mk k x hx ∈ conicP2 k := by
    intro x hx h
    obtain ⟨c, _, e⟩ := repm x hx
    show q3 _ = 0
    rw [e, q3_smul, h, mul_zero]
  open OMA.S_mo_429120 OMA_H_S Projectivization in
  have memL : ∀ (a x : Fin 3 → k) (hx : x ≠ 0), dot3 a x = 0 → mk k x hx ∈ lineP2 a := by
    intro a x hx h
    obtain ⟨c, _, e⟩ := repm x hx
    show dot3 a _ = 0
    rw [e, dot_smul, h, mul_zero]
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) two_pos
  have I0 : I ≠ 0 := by rintro rfl; simp at hI
  open OMA.S_mo_429120 OMA_H_S Projectivization in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : (![1, I, 0] : Fin 3 → k) ≠ 0 := fun h => by simpa using congr_fun h 0
    exact ⟨_, memC _ hx (by simp [q3, hI])⟩
  · intro x a b c
    ext i; fin_cases i
    · exact (mul_eq_zero.mp a).resolve_left h2
    · exact (mul_eq_zero.mp b).resolve_left h2
    · exact (mul_eq_zero.mp c).resolve_left h2
  · intro x a b c d
    ext i; fin_cases i
    · exact (mul_eq_zero.mp a).resolve_left h2
    · exact (mul_eq_zero.mp b).resolve_left h2
    · exact (mul_eq_zero.mp c).resolve_left h2
    · exact (mul_eq_zero.mp (neg_eq_zero.mp d)).resolve_left h2
  · intro p
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (OMA.S_mo_429120.q3 p.rep) (n := 2) two_pos
    exact ⟨_, (OMA_H_S.fib p s hs _).mpr (Or.inl rfl)⟩
  · intro p
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (OMA.S_mo_429120.q3 p.rep) (n := 2) two_pos
    constructor
    · intro hp
      have hp' : OMA.S_mo_429120.q3 p.rep = 0 := hp
      have s0 : s = 0 := sq_eq_zero_iff.mp (hs.trans hp')
      subst s0
      refine ⟨_, (OMA_H_S.fib p 0 hs _).mpr (Or.inl rfl), fun q hq => ?_⟩
      rcases (OMA_H_S.fib p 0 hs q).mp hq with h | h
      · exact h
      · simpa only [neg_zero] using h
    · intro hp
      refine ⟨_, _, ?_, OMA_H_S.fib p s hs⟩
      intro h
      rw [Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨c, hc⟩ := h
      have hc1 : c = 1 := by
        have := congrArg OMA.S_mo_429120.proj3 hc
        rw [OMA_H_S.proj_smul, OMA_H_S.proj_lift, OMA_H_S.proj_lift] at this
        exact smul_left_injective k p.rep_nonzero (by simpa using this)
      rw [hc1, one_smul] at hc
      have := congr_fun hc 3
      change -s = s at this
      have s0 : s = 0 := (mul_eq_zero.mp (show (2:k) * s = 0 by linear_combination -this)).resolve_left h2
      apply hp
      show OMA.S_mo_429120.q3 p.rep = 0
      rw [← hs, s0]; ring
  · intro a ha
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    intro P_dual P_tan P_lift P_two
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    have dt : P_dual ↔ P_tan := by
      constructor
      · intro hA
        have hA' : q3 a = 0 := hA
        have haa : dot3 a a = 0 := by unfold q3 at hA'; unfold dot3; linear_combination hA'
        refine ⟨mk k a ha, ⟨memC a ha hA', memL a a ha haa⟩, ?_⟩
        rintro p ⟨hc, hl⟩
        obtain ⟨l, e⟩ := iso a p.rep ha hA' hl hc
        conv_lhs => rw [← p.mk_rep]
        rw [mk_eq_mk_iff']
        exact ⟨l, e.symm⟩
      · intro ht
        by_contra hA
        obtain ⟨u, v, hu, hv, hqu, hqv, huv, _⟩ := basis2 h2 a ha hA
        have du : ∀ c : k, dot3 u (u + c • v) = 1 := by
          intro c
          have : dot3 u (u + c • v) = q3 u + c * dot3 u v := by
            simp only [q3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, hqu, huv]; ring
        have dv : ∀ c : k, dot3 v (u + c • v) = c := by
          intro c
          have : dot3 v (u + c • v) = dot3 u v + c * q3 v := by
            simp only [q3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, hqv, huv]; ring
        have ne : ∀ c : k, u + c • v ≠ 0 := by
          intro c h
          have := du c
          rw [h] at this
          simp [dot3] at this
        have mem : ∀ c : k, c^2 = -1 → mk k _ (ne c) ∈ conicP2 k ∧ mk k _ (ne c) ∈ lineP2 a := by
          intro c hc
          constructor
          · apply memC
            have : q3 (u + c • v) = q3 u + c^2 * q3 v + 2 * c * dot3 u v := by
              simp only [q3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [this, hqu, hqv, huv, hc]; ring
          · apply memL
            have : dot3 a (u + c • v) = dot3 a u + c * dot3 a v := by
              simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [this, hu, hv]; ring
        have := ht.unique (mem I hI) (mem (-I) (by rw [neg_sq, hI]))
        rw [mk_eq_mk_iff'] at this
        obtain ⟨c, hc⟩ := this
        have c1 := congrArg (dot3 u) hc
        rw [dot_smul, du, du, mul_one] at c1
        rw [c1, one_smul] at hc
        have c2 := congrArg (dot3 v) hc
        rw [dv, dv] at c2
        exact I0 ((mul_eq_zero.mp (show (2:k) * I = 0 by linear_combination -c2)).resolve_left h2)
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    have W_of : ∀ W : Submodule k (Fin 4 → k), projLine3 W ⊆ quadricP3 k →
        (∀ q ∈ projLine3 W, dot3 a (proj3 q.rep) = 0) →
        ∀ p ∈ W, q4 p = 0 ∧ dot3 a (proj3 p) = 0 := by
      intro W hQ hL p hp
      by_cases p0 : p = 0
      · subst p0; simp [q4, dot3, proj3]
      obtain ⟨c, c0, e⟩ := repm p p0
      have m : mk k p p0 ∈ projLine3 W := by
        show _ ∈ W
        rw [e]; exact W.smul_mem _ hp
      have h1 : q4 (mk k p p0).rep = 0 := hQ m
      have h3 := hL _ m
      rw [e] at h1 h3
      rw [proj_smul, dot_smul] at h3
      have : q4 (c • p) = c^2 * q4 p := by
        simp only [q4, Pi.smul_apply, smul_eq_mul]; ring
      rw [this] at h1
      exact ⟨(mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 c0), (mul_eq_zero.mp h3).resolve_left c0⟩
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    have dl : P_dual → P_lift ∧ P_two := by
      intro hA
      have hA' : q3 a = 0 := hA
      have haa : dot3 a a = 0 := by unfold q3 at hA'; unfold dot3; linear_combination hA'
      obtain ⟨b, hb, hqb⟩ := unit_perp h2 a ha
      have qab : ∀ s t : k, q3 (s • a + t • b) = t^2 := by
        intro s t
        have : q3 (s • a + t • b) = s^2 * q3 a + t^2 * q3 b + 2*s*t*dot3 a b := by
          simp only [q3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, hA', hqb, hb]; ring
      have dab : ∀ s t : k, dot3 a (s • a + t • b) = 0 := by
        intro s t
        have : dot3 a (s • a + t • b) = s * dot3 a a + t * dot3 a b := by
          simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, haa, hb]; ring
      have span : ∀ x, dot3 a x = 0 → ∃ s t : k, x = s • a + t • b := by
        intro x hx
        set t := dot3 b x with ht
        set y := x - t • b with hy
        have ay : dot3 a y = 0 := by
          have : dot3 a y = dot3 a x - t * dot3 a b := by
            simp only [hy, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, hx, hb]; ring
        have by' : dot3 b y = 0 := by
          have : dot3 b y = dot3 b x - t * q3 b := by
            simp only [hy, q3, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, hqb, ← ht]; ring
        set c : Fin 3 → k := ![b 1 * y 2 - b 2 * y 1, b 2 * y 0 - b 0 * y 2, b 0 * y 1 - b 1 * y 0] with hc
        obtain ⟨l, hl⟩ := par a c ha (by
          unfold dot3 at ay hb
          intro i j
          fin_cases i <;> fin_cases j <;> simp [hc] <;> first
            | linear_combination b 2 * ay - y 2 * hb
            | linear_combination -(b 2 * ay - y 2 * hb)
            | linear_combination b 1 * ay - y 1 * hb
            | linear_combination -(b 1 * ay - y 1 * hb)
            | linear_combination b 0 * ay - y 0 * hb
            | linear_combination -(b 0 * ay - y 0 * hb))
        have qc : q3 c = q3 b * q3 y - (dot3 b y)^2 := by simp [hc, q3, dot3]; ring
        rw [hl, q3_smul, hA', hqb, by'] at qc
        have qy : q3 y = 0 := by linear_combination -qc
        obtain ⟨s, hs⟩ := iso a y ha hA' ay qy
        refine ⟨s, t, ?_⟩
        rw [← hs, hy]; abel
      have fr : ∀ e : k, e ≠ 0 → Module.finrank k (LinearMap.range (emb a b e)) = 2 := by
        intro e e0
        rw [LinearMap.finrank_range_of_inj]
        · simp
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        have c1 : c 1 = 0 := by
          have := congr_fun hc 3
          change e * c 1 = 0 at this
          exact (mul_eq_zero.mp this).resolve_left e0
        have := congrArg proj3 hc
        change proj3 (lift _ _) = _ at this
        rw [proj_lift, c1, zero_smul, add_zero] at this
        have z : proj3 (0 : Fin 4 → k) = 0 := by ext i; fin_cases i <;> rfl
        rw [z] at this
        have c0 := (smul_eq_zero.mp this).resolve_right ha
        ext i; fin_cases i <;> assumption
      have inW : ∀ e : k, e^2 = 1 → ∀ p ∈ LinearMap.range (emb a b e), q4 p = 0 ∧ dot3 a (proj3 p) = 0 := by
        rintro e he p ⟨c, rfl⟩
        change q4 (lift _ _) = 0 ∧ dot3 a (proj3 (lift _ _)) = 0
        rw [q4_lift, proj_lift, qab, dab]
        exact ⟨by linear_combination -(c 1)^2 * he, rfl⟩
      have sub : ∀ e : k, e^2 = 1 → projLine3 (LinearMap.range (emb a b e)) ⊆ quadricP3 k :=
        fun e he q hq => (inW e he _ hq).1
      have cover : ∀ p : Fin 4 → k, q4 p = 0 → dot3 a (proj3 p) = 0 →
          p ∈ LinearMap.range (emb a b 1) ∨ p ∈ LinearMap.range (emb a b (-1)) := by
        intro p hq hd
        obtain ⟨s, t, e⟩ := span _ hd
        rw [q4_eq, e, qab] at hq
        have : (p 3)^2 = t^2 := by linear_combination -hq
        have go : ∀ ε : k, p 3 = ε * t → p ∈ LinearMap.range (emb a b ε) := by
          intro ε h
          refine ⟨![s, t], ?_⟩
          change lift (s • a + t • b) (ε * t) = p
          rw [← e, ← h, lift_proj]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
        · exact Or.inl (go 1 (by rw [h, one_mul]))
        · exact Or.inr (go (-1) (by rw [h]; ring))
      have s1 : (1:k)^2 = 1 := one_pow 2
      have sm : (-1:k)^2 = 1 := by ring
      constructor
      · refine ⟨_, fr 1 one_ne_zero, sub 1 s1, fun q hq => (inW 1 s1 _ hq).2, ?_⟩
        intro p hp
        have hp' : dot3 a p.rep = 0 := hp
        obtain ⟨s, t, e⟩ := span _ hp'
        have m : lift p.rep t ∈ LinearMap.range (emb a b 1) := by
          refine ⟨![s, t], ?_⟩
          change lift (s • a + t • b) (1 * t) = _
          rw [← e, one_mul]
        have ht : t^2 = q3 p.rep := by rw [e, qab]
        refine ⟨mk k (lift p.rep t) (lift_ne p.rep_nonzero _), ?_, (fib p t ht _).mpr (Or.inl rfl)⟩
        obtain ⟨c, _, ec⟩ := repm (lift p.rep t) (lift_ne p.rep_nonzero _)
        show _ ∈ LinearMap.range (emb a b 1)
        rw [ec]; exact Submodule.smul_mem _ _ m
      · refine ⟨_, _, fr 1 one_ne_zero, fr (-1) (neg_ne_zero.mpr one_ne_zero), ?_, ?_⟩
        · intro h
          have m : lift b 1 ∈ LinearMap.range (emb a b 1) := by
            refine ⟨![0, 1], ?_⟩
            change lift ((0:k) • a + (1:k) • b) (1 * 1) = _
            rw [zero_smul, one_smul, zero_add, one_mul]
          rw [h] at m
          obtain ⟨c, hc⟩ := m
          change lift (c 0 • a + c 1 • b) (-1 * c 1) = lift b 1 at hc
          have c1 : c 1 = -1 := by
            have := congr_fun hc 3
            change -1 * c 1 = 1 at this
            linear_combination -this
          have := congrArg proj3 hc
          rw [proj_lift, proj_lift, c1] at this
          have e2 : c 0 • a = (2:k) • b := by
            rw [two_smul]
            conv_rhs => arg 1; rw [← this]
            rw [neg_one_smul]; abel
          have := congrArg q3 e2
          rw [q3_smul, q3_smul, hA', hqb, mul_zero, mul_one] at this
          exact h2 (sq_eq_zero_iff.mp this.symm)
        · intro q
          constructor
          · rintro ⟨hq, hl⟩
            have hl' : dot3 a (piQ q hq).rep = 0 := hl
            have : dot3 a (proj3 q.rep) = 0 := by
              unfold piQ at hl'
              obtain ⟨c, c0, ec⟩ := repm (proj3 q.rep) (by
                intro h0
                have h4 : q4 q.rep = 0 := hq
                rw [q4_eq, h0] at h4
                apply q.rep_nonzero
                have h3 : q.rep 3 = 0 := sq_eq_zero_iff.mp (by
                  simp only [q3, Pi.zero_apply] at h4
                  linear_combination -h4)
                rw [← lift_proj q.rep, h0, h3]
                ext i; fin_cases i <;> rfl)
              rw [ec, dot_smul] at hl'
              exact (mul_eq_zero.mp hl').resolve_left c0
            exact cover _ hq this
          · intro h
            have g : q4 q.rep = 0 ∧ dot3 a (proj3 q.rep) = 0 := by
              rcases h with h | h
              · exact inW 1 s1 _ h
              · exact inW (-1) sm _ h
            refine ⟨g.1, ?_⟩
            unfold piQ
            apply memL
            exact g.2
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    have ld : P_lift → P_dual := by
      rintro ⟨W, hW, hQ, hL, _⟩
      by_contra hA
      exact noW h2 a ha hA W hW (W_of W hQ hL)
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    have td : P_two → P_dual := by
      rintro ⟨W, W2, hW, _, _, hiff⟩
      by_contra hA
      refine noW h2 a ha hA W hW (W_of W ?_ ?_)
      · intro q hq
        obtain ⟨h, _⟩ := (hiff q).mpr (Or.inl hq)
        exact h
      · intro q hq
        obtain ⟨h, hl⟩ := (hiff q).mpr (Or.inl hq)
        have hl' : dot3 a (piQ q h).rep = 0 := hl
        unfold piQ at hl'
        by_cases h0 : proj3 q.rep = 0
        · rw [h0]; simp [dot3]
        obtain ⟨c, c0, ec⟩ := repm (proj3 q.rep) h0
        rw [ec, dot_smul] at hl'
        exact (mul_eq_zero.mp hl').resolve_left c0
    refine ⟨dt, ⟨fun h => (dl (dt.mpr h)).1, fun h => dt.mp (ld h)⟩,
      ⟨fun h => (dl (ld h)).2, fun h => (dl (td h)).1⟩, ?_⟩
    intro hnt
    have hA : OMA.S_mo_429120.q3 a ≠ 0 := fun h => hnt (dt.mp h)
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    obtain ⟨u, v, hu, hv, hqu, hqv, huv, hsp⟩ := basis2 h2 a ha hA
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    have mem : ∀ c : Fin 3 → k, lift (c 0 • u + c 1 • v) (c 2) ∈ planeSub a := by
      intro c
      show dot3 a (proj3 _) = 0
      rw [proj_lift]
      have : dot3 a (c 0 • u + c 1 • v) = c 0 * dot3 a u + c 1 * dot3 a v := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, hu, hv]; ring
    open OMA.S_mo_429120 OMA_H_S Projectivization in
    let φ : (Fin 3 → k) ≃ₗ[k] planeSub a :=
      { toFun := fun c => ⟨_, mem c⟩
        map_add' := fun x y => by
          apply Subtype.ext
          ext i; fin_cases i <;> simp [lift] <;> ring
        map_smul' := fun r x => by
          apply Subtype.ext
          ext i; fin_cases i <;> simp [lift] <;> ring
        invFun := fun p => ![dot3 u (proj3 p.1), dot3 v (proj3 p.1), p.1 3]
        left_inv := fun c => by
          have e1 : dot3 u (c 0 • u + c 1 • v) = c 0 * q3 u + c 1 * dot3 u v := by
            simp only [q3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have e2 : dot3 v (c 0 • u + c 1 • v) = c 0 * dot3 u v + c 1 * q3 v := by
            simp only [q3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          ext i; fin_cases i
          · show dot3 u (proj3 (lift _ _)) = c 0
            rw [proj_lift, e1, hqu, huv]; ring
          · show dot3 v (proj3 (lift _ _)) = c 1
            rw [proj_lift, e2, hqv, huv]; ring
          · rfl
        right_inv := fun p => by
          apply Subtype.ext
          show lift (dot3 u (proj3 p.1) • u + dot3 v (proj3 p.1) • v) (p.1 3) = p.1
          rw [← hsp _ p.2, lift_proj] }
    refine ⟨φ, MvPolynomial.X 0 ^2 + MvPolynomial.X 1 ^2 - MvPolynomial.X 2 ^2, ?_, OMA_H_S.irr h2, ?_, ?_⟩
    · exact (((MvPolynomial.isHomogeneous_X _ _).pow 2).add ((MvPolynomial.isHomogeneous_X _ _).pow 2)).sub
        ((MvPolynomial.isHomogeneous_X _ _).pow 2)
    · intro c
      have e : OMA.S_mo_429120.q4 (φ c).1 = c 0^2 + c 1^2 - c 2^2 := by
        change OMA.S_mo_429120.q4 (OMA_H_S.lift (c 0 • u + c 1 • v) (c 2)) = _
        rw [OMA_H_S.q4_lift]
        have : OMA.S_mo_429120.q3 (c 0 • u + c 1 • v) = c 0^2 * OMA.S_mo_429120.q3 u
            + c 1^2 * OMA.S_mo_429120.q3 v + 2 * c 0 * c 1 * OMA.S_mo_429120.dot3 u v := by
          simp only [OMA.S_mo_429120.q3, OMA.S_mo_429120.dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, hqu, hqv, huv]; ring
      rw [e]; simp
    · intro c h
      have h0 := h 0
      have h1 := h 1
      have h3 := h 2
      simp [MvPolynomial.pderiv_X, Pi.single_apply] at h0 h1 h3
      ext i; fin_cases i
      · exact h0.resolve_left h2
      · exact h1.resolve_left h2
      · exact h3.resolve_left h2
