import OMAStatements.S_mo_117369
import Mathlib

-- Problem: mo-117369
-- Upstream: https://mathoverflow.net/questions/117369
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_117369.main := by
  classical
  intro X G J H F S _ _ _ _ _ _ _ a i z deg value fiber ha hcl hi hsurj hz1 hzneg hlift hcard hmem hsum h42 h44
  have zz : z * z = 1 := by
    apply eq_of_smul_eq_smul (α := J)
    intro t
    rw [mul_smul, hzneg, hzneg, one_smul, neg_neg]
  have zc : ∀ h : H, h * z = z * h := by
    intro h
    apply eq_of_smul_eq_smul (α := J)
    intro t
    rw [mul_smul, mul_smul, hzneg, hzneg, smul_neg]
  have P1 : (∃ g, i g = z) ↔ ∃ f, deg f = 2 := by
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨p⟩ := (inferInstance : Nonempty X)
      obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset ({p, g • p, g⁻¹ • p} : Finset X)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      obtain ⟨hr1, hr2, hr3⟩ := hr
      have h := hlift g p r
      rw [hg, hzneg] at h
      have key : a p + a (g • p) = a r + a (g • r) := by
        rw [add_comm (a p), ← sub_eq_sub_iff_add_eq_add, ← h, neg_sub]
      have n1 : p ≠ r := fun e => hr1 e.symm
      have n2 : p ≠ g • r := by
        intro e; apply hr3; rw [e, inv_smul_smul]
      have n3 : g • p ≠ r := fun e => hr2 e.symm
      have n4 : g • p ≠ g • r := fun e => n1 (smul_left_cancel g e)
      obtain ⟨f, u, v, hu, -⟩ := h42 p (g • p) r (g • r) n1 n2 n3 n4 key
      exact ⟨f, by rw [← hcard f u, hu]; rfl⟩
    · rintro ⟨f, hf⟩
      obtain ⟨g, hg⟩ := h44 f hf
      have C : ∀ p, ((fiber f (value f p)).map a).sum = a p + a (g • p) := by
        intro p
        have hc : (fiber f (value f p)).card = 2 := by rw [hcard, hf]
        obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp hc
        have mx : ∀ q, q ∈ fiber f (value f p) ↔ q = p ∨ q = g • p := by
          intro q; rw [hmem, hg]
        have hp := (mx p).2 (Or.inl rfl)
        have hgp := (mx (g • p)).2 (Or.inr rfl)
        have hx := (mx x).1 (by rw [hxy]; simp)
        have hy := (mx y).1 (by rw [hxy]; simp)
        rw [hxy] at hp hgp ⊢
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp hgp
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
        · have e : g • p = p := by
            rcases hgp with h | h
            · rw [h, hx]
            · rw [h, hy]
          rw [e]
        · exact add_comm _ _
        · have e : p = g • p := by
            rcases hp with h | h
            · exact h.trans hx
            · exact h.trans hy
          rw [← e]
      have Ceq : ∀ p q, a p + a (g • p) = a q + a (g • q) := by
        intro p q; rw [← C p, ← C q]; exact hsum f _ _
      refine ⟨g, ?_⟩
      apply eq_of_smul_eq_smul (α := J)
      have hEq : Set.EqOn (DistribMulAction.toAddMonoidHom J (i g))
          (DistribMulAction.toAddMonoidHom J z) {t | ∃ p q, t = a p - a q} := by
        rintro t ⟨p, q, rfl⟩
        simp only [DistribMulAction.toAddMonoidHom_apply]
        rw [hlift, hzneg]
        have := Ceq p q
        rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm]
        exact this
      intro t
      let K : AddSubgroup J :=
        { carrier := {t | i g • t = z • t}
          add_mem' := by
            intro x y hx hy
            simp only [Set.mem_setOf_eq] at hx hy ⊢
            rw [smul_add, smul_add, hx, hy]
          zero_mem' := by
            simp only [Set.mem_setOf_eq, smul_zero]
          neg_mem' := by
            intro x hx
            simp only [Set.mem_setOf_eq] at hx ⊢
            rw [smul_neg, smul_neg, hx] }
      have hle : AddSubgroup.closure {t | ∃ p q, t = a p - a q} ≤ K :=
        (AddSubgroup.closure_le K).2 (fun t ht => by
          have h := hEq ht
          simp only [DistribMulAction.toAddMonoidHom_apply] at h
          exact h)
      rw [hcl] at hle
      exact hle (AddSubgroup.mem_top t)
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro hf
    obtain ⟨g0, hg0⟩ := P1.2 hf
    refine ⟨MulEquiv.ofBijective i ⟨hi, ?_⟩, fun g => rfl⟩
    intro h
    obtain ⟨g, hg | hg⟩ := hsurj h
    · exact ⟨g, hg.symm⟩
    · exact ⟨g * g0, by rw [map_mul, hg0, hg]⟩
  · intro hnf
    have hnz : ∀ g, i g ≠ z := fun g hg => hnf (P1.1 ⟨g, hg⟩)
    let c : ℤˣ → H := fun u => if u = 1 then 1 else z
    have c1 : c 1 = 1 := if_pos rfl
    have cm1 : c (-1) = z := if_neg (by decide)
    have cmul : ∀ u v : ℤˣ, c (u * v) = c u * c v := by
      intro u v
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> simp [c1, cm1, zz]
    have ccomm : ∀ u h, c u * h = h * c u := by
      intro u h
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [c1, one_mul, mul_one]
      · rw [cm1, zc]
    let φ : G × ℤˣ →* H :=
      { toFun := fun x => i x.1 * c x.2
        map_one' := by simp [c1]
        map_mul' := by
          rintro ⟨g, u⟩ ⟨g', v⟩
          simp only [Prod.mk_mul_mk, map_mul, cmul]
          rw [mul_assoc, mul_assoc, ← mul_assoc (c u), ccomm u (i g'), mul_assoc] }
    refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩, fun g => ?_, ?_⟩
    · rintro ⟨g, u⟩ ⟨g', v⟩ hE
      change i g * c u = i g' * c v at hE
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> simp only [c1, cm1, mul_one] at hE
      · rw [hi hE]
      · exfalso; apply hnz (g'⁻¹ * g); rw [map_mul, hE, map_inv, ← mul_assoc, inv_mul_cancel, one_mul]
      · exfalso; apply hnz (g⁻¹ * g'); rw [map_mul, ← hE, map_inv, ← mul_assoc, inv_mul_cancel, one_mul]
      · have : i g = i g' := mul_right_cancel hE
        rw [hi this]
    · intro h
      obtain ⟨g, hg | hg⟩ := hsurj h
      · exact ⟨(g, 1), by change i g * c 1 = h; rw [c1, mul_one, hg]⟩
      · exact ⟨(g, -1), by change i g * c (-1) = h; rw [cm1, hg]⟩
    · change i g * c 1 = i g; rw [c1, mul_one]
    · change i 1 * c (-1) = z; rw [cm1, map_one, one_mul]
  · intro B _ _ hB
    have hJ : Infinite J := Infinite.of_injective a ha
    choose b hb using hB
    apply Infinite.of_injective b
    intro s t hst
    have h1 := hb s 0
    have h2 := hb t 0
    rw [hst, h2] at h1
    exact (by simpa using h1 : t = s).symm
