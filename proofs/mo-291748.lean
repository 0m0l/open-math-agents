import OMAStatements.S_mo_291748
import Mathlib

open OMA.S_mo_291748

universe u

lemma h291_key {R : Type u} [CommRing R] {I : Ideal R} (h : StarProperty I) {x : R}
    (hI : I = Ideal.span {x}) (b c : R) (hbc : b + c ∣ x) : b ∣ x ∨ c ∣ x := by
  obtain ⟨d, hd⟩ := hbc
  let J : ULift.{u} Bool → Ideal R :=
    fun t => cond t.down (Ideal.span {b}) (Ideal.span {c})
  have h1 : b * d ∈ J (ULift.up true) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b)
  have h2 : c * d ∈ J (ULift.up false) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c)
  have hJ : I ≤ ⨆ t, J t := by
    rw [hI, Ideal.span_singleton_le_iff_mem, hd, add_mul]
    exact Ideal.add_mem _ (Ideal.mem_iSup_of_mem _ h1) (Ideal.mem_iSup_of_mem _ h2)
  obtain ⟨⟨t⟩, ht⟩ := h J hJ
  rw [hI, Ideal.span_singleton_le_iff_mem] at ht
  cases t
  · exact Or.inr (Ideal.mem_span_singleton.1 ht)
  · exact Or.inl (Ideal.mem_span_singleton.1 ht)

lemma h291_zero {R : Type u} [CommRing R] {I : Ideal R} (h : StarProperty I) {x : R}
    (hI : I = Ideal.span {x}) : x ≠ 0 := by
  intro h0
  have hb : I ≤ ⨆ i : PEmpty.{u+1}, (fun _ => (⊥ : Ideal R)) i := by
    rw [hI, h0, Ideal.span_singleton_eq_bot.2 rfl]
    exact bot_le
  obtain ⟨i, _⟩ := @h PEmpty.{u+1} (fun _ => (⊥ : Ideal R)) hb
  exact i.elim

def h291_ideal {R : Type u} [CommRing R] {I : Ideal R} (h : StarProperty I) {x : R}
    (hI : I = Ideal.span {x}) : Ideal R where
  carrier := {b | ¬ b ∣ x}
  zero_mem' := by
    intro h0
    exact h291_zero h hI (zero_dvd_iff.1 h0)
  add_mem' := by
    intro b c hb hc hbc
    rcases h291_key h hI b c hbc with h1 | h1
    · exact hb h1
    · exact hc h1
  smul_mem' := by
    intro c b hb hcb
    apply hb
    have hcb' : c * b ∣ x := hcb
    exact dvd_trans (dvd_mul_left b c) hcb'

lemma h291_M {R : Type u} [CommRing R] {I : Ideal R} (h : StarProperty I) {x : R}
    (hI : I = Ideal.span {x}) :
    ∃ M : Ideal R, (M : Set R) = {a | ¬ a ∣ x} ∧ M ≠ ⊤ := by
  refine ⟨h291_ideal h hI, rfl, ?_⟩
  intro hM
  have h1 : (1 : R) ∈ h291_ideal h hI := hM ▸ Submodule.mem_top
  exact h1 (one_dvd x)

theorem OMA.solution : type_of% @OMA.S_mo_291748.main := by
  intro R _ I
  constructor
  · intro h
    -- I is principal
    have hle : I ≤ ⨆ a : I, Ideal.span {(a : R)} := by
      intro y hy
      have hy' : y ∈ (fun a : I => Ideal.span {(a : R)}) ⟨y, hy⟩ :=
        Ideal.mem_span_singleton_self y
      exact Submodule.mem_iSup_of_mem (ι := I) _ hy'
    obtain ⟨⟨a, ha⟩, hIa⟩ := h (fun a : I => Ideal.span {(a : R)}) hle
    have hI : I = Ideal.span {a} := le_antisymm hIa
      ((Ideal.span_singleton_le_iff_mem I).2 ha)
    refine ⟨a, hI, ?_⟩
    exact h291_M h hI
  · rintro ⟨x, hI, M, hM, _⟩ A J hle
    by_contra hne
    push_neg at hne
    have hJM : ∀ i, J i ≤ M := by
      intro i j hj
      have : j ∈ (M : Set R) := by
        rw [hM]
        intro hdiv
        apply hne i
        rw [hI, Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_of_dvd _ hdiv hj
      exact this
    have hx : x ∈ M := iSup_le hJM (hle (hI ▸ Ideal.mem_span_singleton_self x))
    have : x ∈ (M : Set R) := hx
    rw [hM] at this
    exact this (dvd_refl x)
