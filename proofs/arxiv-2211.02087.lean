import OMAStatements.S_arxiv_2211_02087
import Mathlib

namespace OMA.P_arxiv_2211_02087

open OMA.S_arxiv_2211_02087 Polynomial

private theorem eval_ne_zero_of_coprime {L : Type} [Field L] {F G : Polynomial L}
    (hcop : IsCoprime F G) {u : L} (hF : F.eval u = 0) : G.eval u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hcop
  intro hG
  have h := congrArg (eval u) hab
  simp [hF, hG] at h

/-- Lift the roots in the power coordinate, keeping their multiplicities. -/
private theorem preimage_product {L : Type} [Field L] [IsAlgClosed L]
    {F G : Polynomial L} {m : ℕ} (hm : 0 < m) (hF : F.Monic)
    (hcop : IsCoprime F G) (hzero : F.eval 0 = 0) (hdeg : G.natDegree < F.natDegree)
    {z : L} (hz : z ≠ 0) :
    ∃ xs : List L, xs.length = F.natDegree ∧
      (∀ x ∈ xs, x ≠ 0 ∧ projectiveMap F G m (some x) = some z) ∧
      xs.prod ^ m = ((-1 : L) ^ F.natDegree * (-G.eval 0)) * z := by
  classical
  let p := F - C z * G
  have hl : (C z * G).natDegree < F.natDegree :=
    (natDegree_C_mul_le z G).trans_lt hdeg
  have hn : p.natDegree = F.natDegree := natDegree_sub_eq_left_of_natDegree_lt hl
  have hmonic : p.Monic := by
    change p.leadingCoeff = 1
    rw [show p = F - C z * G from rfl, leadingCoeff_sub_of_degree_lt (degree_lt_degree hl)]
    exact hF
  have hsplit : p.Splits := splits_iff_card_roots.mpr IsAlgClosed.card_roots_eq_natDegree
  have hg0 : G.eval 0 ≠ 0 := eval_ne_zero_of_coprime hcop hzero
  choose r hr using fun u : L => IsAlgClosed.exists_pow_nat_eq u hm
  let xs := (p.roots.map r).toList
  have hlift : (p.roots.map r).prod ^ m = p.roots.prod := by
    rw [← Multiset.prod_map_pow (f := r)]
    simp [hr]
  refine ⟨xs, by simp [xs, IsAlgClosed.card_roots_eq_natDegree, hn], ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hx)
    have he : F.eval u = z * G.eval u := by
      apply sub_eq_zero.mp
      simpa [p, IsRoot] using (mem_roots hmonic.ne_zero).mp hu
    have hnu : u ≠ 0 := by
      intro h
      subst u
      exact (mul_ne_zero hz hg0) (he.symm.trans hzero)
    have hg : G.eval u ≠ 0 := by
      intro h
      apply (eval_ne_zero_of_coprime hcop (he.trans (by simp [h]))) h
    refine ⟨fun h => hnu (by rw [← hr u, h, zero_pow hm.ne']), ?_⟩
    rw [projectiveMap, hr u, if_neg hg]
    exact congrArg some ((div_eq_iff hg).mpr he)
  · have hc : p.coeff 0 = -(z * G.eval 0) := by
      rw [coeff_zero_eq_eval_zero]
      simp [p, hzero]
    have hv := hsplit.coeff_zero_eq_prod_roots_of_monic hmonic
    rw [hn] at hv
    calc
      xs.prod ^ m = p.roots.prod := by simpa [xs, Multiset.prod_toList] using hlift
      _ = (-1 : L) ^ F.natDegree * p.coeff 0 := by
        rw [hv, ← mul_assoc, ← mul_pow]
        simp
      _ = _ := by rw [hc]; ring

private theorem has_nonzero_preimage {L : Type} [Field L] [IsAlgClosed L]
    {F G : Polynomial L} {m : ℕ} (hm : 0 < m) (hF : F.Monic)
    (hcop : IsCoprime F G) (hzero : F.eval 0 = 0) (hdeg : G.natDegree < F.natDegree)
    (b : Option L)
    (hb : ¬ ((b = some 0 ∨ b = none) ∧ projectiveMap F G m ⁻¹' {b} = {b})) :
    ∃ x : L, x ≠ 0 ∧ projectiveMap F G m (some x) = b := by
  by_cases hedge : b = some 0 ∨ b = none
  · by_contra! hx
    apply hb
    refine ⟨hedge, Set.ext fun x => ?_⟩
    change (projectiveMap F G m x = b) ↔ x = b
    cases x with
    | none => rfl
    | some x =>
      by_cases he : x = 0
      · subst x
        simp [projectiveMap, zero_pow hm.ne', hzero, eval_ne_zero_of_coprime hcop hzero]
      · have hne : some x ≠ b := by rcases hedge with rfl | rfl <;> simp [he]
        simp [hx x he, hne]
  · cases b with
    | none => exact (hedge (Or.inr rfl)).elim
    | some z =>
      have hz : z ≠ 0 := fun h => hedge (Or.inl (congrArg some h))
      obtain ⟨xs, hlen, hxs, _⟩ := preimage_product hm hF hcop hzero hdeg hz
      cases xs with
      | nil => simp at hlen; omega
      | cons x xs => exact ⟨x, hxs x (by simp)⟩

private def ratios {L : Type} [Field L] (B : Set L) : Set L :=
  {r | ∃ x ∈ B, x ≠ 0 ∧ ∃ y ∈ B, y ≠ 0 ∧ r = x / y}

private theorem list_prod_div_mem {L : Type} [Field L] {B : Set L}
    (xs ys : List L) (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x ∈ B ∧ x ≠ 0) (hy : ∀ y ∈ ys, y ∈ B ∧ y ≠ 0) :
    xs.prod / ys.prod ∈ Submonoid.closure (ratios B) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx₀ := hx x (by simp)
      have hy₀ := hy y (by simp)
      have hhead : x / y ∈ Submonoid.closure (ratios B) :=
        Submonoid.subset_closure ⟨x, hx₀.1, hx₀.2, y, hy₀.1, hy₀.2, rfl⟩
      have htail := ih ys (by simpa using hlen)
        (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha))
      rw [List.prod_cons, List.prod_cons, mul_div_mul_comm]
      exact mul_mem hhead htail

theorem roots_mem_adjoin {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    {F G : Polynomial L} {m : ℕ} (hm : 0 < m) (hF : F.Monic)
    (hcop : IsCoprime F G) (hzero : F.eval 0 = 0) (hdeg : G.natDegree < F.natDegree)
    (b : Option L)
    (hb : ¬ ((b = some 0 ∨ b = none) ∧ projectiveMap F G m ⁻¹' {b} = {b})) :
    ∀ (j : ℕ) (z : L), z ^ (m ^ j) = 1 →
      z ∈ IntermediateField.adjoin K (backwardOrbit (projectiveMap F G m) b) := by
  let φ := projectiveMap F G m
  let B := backwardOrbit φ b
  let R := Submonoid.closure (ratios B)
  let T := IntermediateField.adjoin K B
  have hstep {x y : L} (hy : y ∈ B) (he : φ (some x) = some y) : x ∈ B := by
    obtain ⟨n, _, hn⟩ := hy
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    rw [Function.iterate_succ_apply, he, hn]
  have hroot (q : L) (hq : q ^ m = 1) : q ∈ R := by
    obtain ⟨x, hx, he⟩ := has_nonzero_preimage hm hF hcop hzero hdeg b hb
    have hmul : φ (some (q * x)) = b := by
      classical
      have hp : (q * x) ^ m = x ^ m := by rw [mul_pow, hq, one_mul]
      have heval := congrArg (fun u : L =>
        if G.eval u = 0 then none else some (F.eval u / G.eval u)) hp
      change φ (some (q * x)) = φ (some x) at heval
      exact heval.trans he
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hq
      exact zero_ne_one hq
    exact Submonoid.subset_closure
      ⟨q * x, ⟨1, by omega, by simpa using hmul⟩, mul_ne_zero hq0 hx,
        x, ⟨1, by omega, by simpa using he⟩, hx, (mul_div_cancel_right₀ q hx).symm⟩
  have hscale : ((-1 : L) ^ F.natDegree * (-G.eval 0)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (neg_ne_zero.mpr (eval_ne_zero_of_coprime hcop hzero))
  have hdivisible : R ≤ R.map (powMonoidHom m) := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨x, hx, hx0, y, hy, hy0, rfl⟩
    obtain ⟨xs, hlx, hex, hpx⟩ := preimage_product hm hF hcop hzero hdeg hx0
    obtain ⟨ys, hly, hey, hpy⟩ := preimage_product hm hF hcop hzero hdeg hy0
    refine ⟨xs.prod / ys.prod, list_prod_div_mem xs ys (hlx.trans hly.symm)
      (fun a ha => ⟨hstep hx (hex a ha).2, (hex a ha).1⟩)
      (fun a ha => ⟨hstep hy (hey a ha).2, (hey a ha).1⟩), ?_⟩
    change (xs.prod / ys.prod) ^ m = x / y
    rw [div_pow, hpx, hpy, mul_div_mul_left _ _ hscale]
  have hall (j : ℕ) (z : L) (hz : z ^ (m ^ j) = 1) : z ∈ R := by
    induction j generalizing z with
    | zero =>
      have hz' : z = 1 := by simpa using hz
      rw [hz']
      exact R.one_mem
    | succ j ih =>
      have hz' : (z ^ m) ^ (m ^ j) = 1 := by
        rw [← pow_mul, ← pow_succ']
        exact hz
      obtain ⟨u, hu, he⟩ := hdivisible (ih _ hz')
      change u ^ m = z ^ m at he
      have hu0 : u ≠ 0 := by
        intro h
        have hzero' : z ^ m = 0 := he.symm.trans (by rw [h, zero_pow hm.ne'])
        rw [hzero', zero_pow (pow_ne_zero _ hm.ne')] at hz'
        exact zero_ne_one hz'
      have hq : (z / u) ^ m = 1 := by rw [div_pow, ← he, div_self (pow_ne_zero _ hu0)]
      have hzR := R.mul_mem (hroot _ hq) hu
      rwa [div_mul_cancel₀ _ hu0] at hzR
  have hfield (z : L) (hmem : z ∈ Submonoid.closure (ratios B)) : z ∈ T := by
    induction hmem using Submonoid.closure_induction with
    | mem r hr =>
      obtain ⟨x, hx, _, y, hy, _, rfl⟩ := hr
      exact T.div_mem (IntermediateField.subset_adjoin K B hx)
        (IntermediateField.subset_adjoin K B hy)
    | one => exact T.one_mem
    | mul _ _ _ _ hx hy => exact T.mul_mem hx hy
  exact fun j z hz => hfield z (hall j z hz)

end OMA.P_arxiv_2211_02087

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02087.main := by
  intro K _ F G m hm hF _ hcop hzero hdeg _ b
  let i := algebraMap K (AlgebraicClosure K)
  have hF' : (F.map i).Monic := hF.map i
  have hcop' : IsCoprime (F.map i) (G.map i) := hcop.map (Polynomial.mapRingHom i)
  have hzero' : (F.map i).eval 0 = 0 := by
    simpa only [map_zero, hzero] using (Polynomial.eval_map_apply (p := F) (f := i) (0 : K))
  have hdeg' : (G.map i).natDegree < (F.map i).natDegree := by
    simpa only [Polynomial.natDegree_map] using hdeg
  exact OMA.P_arxiv_2211_02087.roots_mem_adjoin (K := K) (m := m)
    (by omega) hF' hcop' hzero' hdeg' (b.map i)
