import OMAStatements.S_mo_28932
import Mathlib

open OMA.S_mo_28932

section
variable {A B : Type*} [BooleanRing A] [BooleanRing B] [Algebra A B]

lemma bjoin_mul (x y : A) : (x + y + x * y) * x = x := by
  have h1 : (x + y + x * y) * x = x * x + (x * y + x * y * x) := by ring
  have h2 : x * y * x = x * y := by
    rw [mul_comm x y, mul_assoc, BooleanRing.mul_self, mul_comm]
  rw [h1, h2, BooleanRing.mul_self, BooleanRing.add_self, add_zero]

lemma one_sub_mem (q : Ideal A) [q.IsPrime] (a : A) (ha : a ∉ q) : 1 - a ∈ q := by
  have : a * (1 - a) ∈ q := by
    rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]; exact q.zero_mem
  rcases Ideal.IsPrime.mem_or_mem inferInstance this with h | h
  · exact absurd h ha
  · exact h

lemma res_zero (q : PrimeSpectrum A) (a : A) (ha : a ∈ q.asIdeal) :
    residue (B := B) q (algebraMap A B a) = 0 := by
  unfold residue
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ ha

lemma res_one (q : PrimeSpectrum A) (a : A) (ha : a ∉ q.asIdeal) :
    residue (B := B) q (algebraMap A B a) = 1 := by
  have h := res_zero (B := B) q (1 - a) (one_sub_mem q.asIdeal a ha)
  rw [map_sub, map_one, map_sub, map_one, sub_eq_zero] at h
  exact h.symm

lemma map_absorb (I : Ideal A) (c : B) (hc : c ∈ I.map (algebraMap A B)) :
    ∃ a ∈ I, algebraMap A B a * c = c := by
  unfold Ideal.map at hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, by rw [← map_mul, BooleanRing.mul_self]⟩
  | zero => exact ⟨0, I.zero_mem, by rw [mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨a', ha', hay⟩ := hy
    refine ⟨a + a' + a * a', I.add_mem (I.add_mem ha ha') (I.mul_mem_right _ ha), ?_⟩
    have e1 : algebraMap A B (a + a' + a * a') * x = x := by
      conv_lhs => rw [← hax]
      rw [← mul_assoc, ← map_mul, bjoin_mul, hax]
    have e2 : algebraMap A B (a + a' + a * a') * y = y := by
      conv_lhs => rw [← hay]
      have : (a + a' + a * a') * a' = a' := by
        rw [show a + a' + a * a' = a' + a + a' * a by ring, bjoin_mul]
      rw [← mul_assoc, ← map_mul, this, hay]
    rw [mul_add, e1, e2]
  | smul r x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, ha, by rw [smul_eq_mul, mul_left_comm, hax]⟩

lemma zero_of_all (c : B) (hc : ∀ q : PrimeSpectrum A, c ∈ q.asIdeal.map (algebraMap A B)) :
    c = 0 := by
  let F : Submonoid A :=
    { carrier := {a | algebraMap A B a * c = c}
      one_mem' := by simp
      mul_mem' := by
        intro a a' ha ha'
        simp only [Set.mem_setOf_eq] at ha ha' ⊢
        rw [map_mul, mul_assoc, ha', ha] }
  by_cases h0 : (0 : A) ∈ F
  · have : algebraMap A B 0 * c = c := h0
    rw [map_zero, zero_mul] at this
    exact this.symm
  · exfalso
    obtain ⟨p, hp, -, hdis⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A) F (by
      rw [Set.disjoint_left]
      intro x hx hxF
      have : x = 0 := (Submodule.mem_bot A).mp hx
      exact h0 (this ▸ hxF))
    obtain ⟨a, ha, hac⟩ := map_absorb p c (hc ⟨p, hp⟩)
    exact Set.disjoint_left.mp hdis ha hac

end

theorem OMA.solution : type_of% @OMA.S_mo_28932.main := by
  intro A B _ _ _ hinj s
  constructor
  · rintro ⟨b, hb, -⟩ p
    exact ⟨1, fun h => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), b, fun q _ => hb q⟩
  · intro h
    choose ap hap bp hbp using h
    -- existence by gluing over a finite subcover
    have hcov : (Set.univ : Set (PrimeSpectrum A)) ⊆
        ⋃ p, (PrimeSpectrum.basicOpen (ap p) : Set (PrimeSpectrum A)) := by
      intro p _
      exact Set.mem_iUnion.mpr ⟨p, (PrimeSpectrum.mem_basicOpen _ _).mpr (hap p)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun p => (PrimeSpectrum.basicOpen (ap p) : Set (PrimeSpectrum A)))
      (fun p => (PrimeSpectrum.basicOpen (ap p)).isOpen) hcov
    have glue : ∀ t : Finset (PrimeSpectrum A), ∃ a : A, ∃ b : B,
        (∀ q : PrimeSpectrum A, a ∉ q.asIdeal → residue q b = s q) ∧
        ∀ q : PrimeSpectrum A, (∃ p ∈ t, ap p ∉ q.asIdeal) → a ∉ q.asIdeal := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty =>
        exact ⟨0, 0, fun q hq => absurd q.asIdeal.zero_mem hq, fun q ⟨p, hp, _⟩ => by simp at hp⟩
      | insert p t hpt ih =>
        obtain ⟨a, b, hab, hinv⟩ := ih
        refine ⟨a + ap p + a * ap p,
          algebraMap A B a * b + algebraMap A B (ap p - a * ap p) * bp p, ?_, ?_⟩
        · intro q hq
          by_cases ha : a ∈ q.asIdeal
          · have hp' : ap p ∉ q.asIdeal := by
              intro h'
              exact hq (q.asIdeal.add_mem (q.asIdeal.add_mem ha h') (q.asIdeal.mul_mem_right _ ha))
            rw [map_add, map_mul, map_mul, res_zero q a ha, zero_mul, zero_add, map_sub, map_mul,
              map_sub, map_mul, res_zero q a ha, zero_mul, sub_zero, res_one q _ hp', one_mul]
            exact hbp p q hp'
          · have h1 : ap p - a * ap p ∈ q.asIdeal := by
              have := q.asIdeal.mul_mem_right (ap p) (one_sub_mem q.asIdeal a ha)
              rw [sub_mul, one_mul] at this
              exact this
            rw [map_add, map_mul, map_mul, res_one q a ha, one_mul, res_zero q _ h1, zero_mul,
              add_zero]
            exact hab q ha
        · rintro q ⟨p', hp', hq⟩ hmem
          have hpa : a ∈ q.asIdeal := by
            have := q.asIdeal.mul_mem_right a hmem
            rwa [bjoin_mul] at this
          have hpp : ap p ∈ q.asIdeal := by
            have := q.asIdeal.mul_mem_right (ap p) hmem
            rwa [show a + ap p + a * ap p = ap p + a + ap p * a by ring, bjoin_mul] at this
          rcases Finset.mem_insert.mp hp' with rfl | hp''
          · exact hq hpp
          · exact hinv q ⟨p', hp'', hq⟩ hpa
    obtain ⟨a, b, hab, hinv⟩ := glue t
    refine ⟨b, fun q => hab q (hinv q ?_), ?_⟩
    · have := ht (Set.mem_univ q)
      simp only [Set.mem_iUnion] at this
      obtain ⟨p, hp, hq⟩ := this
      exact ⟨p, hp, (PrimeSpectrum.mem_basicOpen _ _).mp hq⟩
    · intro b' hb'
      have hz := zero_of_all (b' - b) (fun q => by
        have h1 := hb' q
        have h2 := hab q (hinv q (by
          have := ht (Set.mem_univ q)
          simp only [Set.mem_iUnion] at this
          obtain ⟨p, hp, hq⟩ := this
          exact ⟨p, hp, (PrimeSpectrum.mem_basicOpen _ _).mp hq⟩))
        rw [← h2] at h1
        unfold residue at h1
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at h1
        exact h1)
      exact sub_eq_zero.mp hz
