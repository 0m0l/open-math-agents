import OMAStatements.S_arxiv_2008_13423
import Mathlib

/-!
Proof. Write N = N_A(H ∩ A) and use G = A B (A normal), so every g is a b with a ∈ A, b ∈ B.
* B normalizes H (B ≤ H) and A (A normal), hence H ∩ A, hence N (conjugate x ∈ N by b: the result
  lies in A and normalizes b (H ∩ A) b⁻¹ = H ∩ A).
* N ∩ B ≤ A ∩ B = 1.
* N ≤ N_G(H): for x ∈ N and h = a b ∈ H (a = h b⁻¹ ∈ H ∩ A), x h x⁻¹ = (x a x⁻¹)((x b x⁻¹ b⁻¹) b) ∈ H;
  the same for x⁻¹ ∈ N gives the reverse inclusion. Also B ≤ H ≤ N_G(H), so N B ≤ N_G(H).
* N_G(H) ≤ N B: for g = a b ∈ N_G(H), a = g b⁻¹ ∈ N_G(H) ∩ A normalizes H ∩ A, so a ∈ N.
-/

namespace OMA.P2008

theorem memN {G : Type} [Group G] {g : G} {K : Subgroup G} :
    g ∈ Subgroup.normalizer (K : Set G) ↔ ∀ h, h ∈ K ↔ g * h * g⁻¹ ∈ K := by
  rw [Subgroup.mem_normalizer_iff]

theorem decomp {G : Type} [Group G] {A B : Subgroup G} [A.Normal] (hAB : A ⊔ B = ⊤) (g : G) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  have hg : g ∈ ((A ⊔ B : Subgroup G) : Set G) := by rw [hAB]; exact Subgroup.mem_top g
  rw [Subgroup.normal_mul] at hg
  obtain ⟨a, ha, b, hb, hab⟩ := hg
  exact ⟨a, ha, b, hb, hab⟩

end OMA.P2008

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13423.main := by
  intro G _ A B H hA hAB1 hAB2 hBH hcomm
  haveI := hA
  have BnormH : B ≤ Subgroup.normalizer (H : Set G) := by
    intro b hb
    rw [OMA.P2008.memN]
    intro h
    have hbH := hBH hb
    constructor
    · intro hh; exact H.mul_mem (H.mul_mem hbH hh) (H.inv_mem hbH)
    · intro hh
      have := H.mul_mem (H.mul_mem (H.inv_mem hbH) hh) hbH
      have e : b⁻¹ * (b * h * b⁻¹) * b = h := by group
      rwa [e] at this
  have conjH : ∀ x ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A,
      ∀ h ∈ H, x * h * x⁻¹ ∈ H := by
    intro x hx h hh
    obtain ⟨a, ha, b, hb, rfl⟩ := OMA.P2008.decomp hAB2 h
    have hbH : b ∈ H := hBH hb
    have haH : a ∈ H := by
      have := H.mul_mem hh (H.inv_mem hbH)
      have e : a * b * b⁻¹ = a := by group
      rwa [e] at this
    have hxn := (Subgroup.mem_inf.mp hx).1
    have h1 : x * a * x⁻¹ ∈ H ⊓ A :=
      (OMA.P2008.memN.mp hxn a).mp (Subgroup.mem_inf.mpr ⟨haH, ha⟩)
    have h2 : x * b * x⁻¹ * b⁻¹ ∈ H := hcomm x hx b hb
    have h3 : x * b * x⁻¹ ∈ H := by
      have := H.mul_mem h2 hbH
      have e : x * b * x⁻¹ * b⁻¹ * b = x * b * x⁻¹ := by group
      rwa [e] at this
    have e : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
    rw [e]
    exact H.mul_mem (Subgroup.mem_inf.mp h1).1 h3
  have NnormH : Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A ≤
      Subgroup.normalizer (H : Set G) := by
    intro x hx
    rw [OMA.P2008.memN]
    intro h
    constructor
    · exact conjH x hx h
    · intro hh'
      have := conjH x⁻¹ (Subgroup.inv_mem _ hx) _ hh'
      have e : x⁻¹ * (x * h * x⁻¹) * x⁻¹⁻¹ = h := by group
      rwa [e] at this
  have conjHA : ∀ c ∈ B, ∀ y, y ∈ H ⊓ A → c * y * c⁻¹ ∈ H ⊓ A := by
    intro c hc y hy
    rw [Subgroup.mem_inf] at hy ⊢
    exact ⟨(OMA.P2008.memN.mp (BnormH hc) y).mp hy.1, hA.conj_mem y hy.2 c⟩
  have conjN : ∀ c ∈ B, ∀ x ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A,
      c * x * c⁻¹ ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A := by
    intro c hc x hx
    rw [Subgroup.mem_inf] at hx ⊢
    refine ⟨?_, hA.conj_mem x hx.2 c⟩
    have hxn := OMA.P2008.memN.mp hx.1
    rw [OMA.P2008.memN]
    intro y
    constructor
    · intro hy
      have h1 := conjHA c⁻¹ (B.inv_mem hc) y hy
      have h2 := (hxn _).mp h1
      have h3 := conjHA c hc _ h2
      have e : c * (x * (c⁻¹ * y * c⁻¹⁻¹) * x⁻¹) * c⁻¹ = c * x * c⁻¹ * y * (c * x * c⁻¹)⁻¹ := by
        group
      rwa [e] at h3
    · intro hy
      have h1 := conjHA c⁻¹ (B.inv_mem hc) _ hy
      have e : c⁻¹ * (c * x * c⁻¹ * y * (c * x * c⁻¹)⁻¹) * c⁻¹⁻¹ = x * (c⁻¹ * y * c⁻¹⁻¹) * x⁻¹ := by
        group
      rw [e] at h1
      have h2 := (hxn _).mpr h1
      have h3 := conjHA c hc _ h2
      have e2 : c * (c⁻¹ * y * c⁻¹⁻¹) * c⁻¹ = y := by group
      rwa [e2] at h3
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [OMA.P2008.memN]
    intro x
    constructor
    · exact conjN b hb x
    · intro hx
      have := conjN b⁻¹ (B.inv_mem hb) _ hx
      have e : b⁻¹ * (b * x * b⁻¹) * b⁻¹⁻¹ = x := by group
      rwa [e] at this
  · rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    have : x ∈ A ⊓ B := Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp hx.1).2, hx.2⟩
    rw [hAB1] at this
    exact this
  · apply le_antisymm
    · intro g hg
      obtain ⟨a, ha, b, hb, rfl⟩ := OMA.P2008.decomp hAB2 g
      have hbn := BnormH hb
      have han : a ∈ Subgroup.normalizer (H : Set G) := by
        have := (Subgroup.normalizer (H : Set G)).mul_mem hg
          ((Subgroup.normalizer (H : Set G)).inv_mem hbn)
        have e : a * b * b⁻¹ = a := by group
        rwa [e] at this
      have haN : a ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A := by
        rw [Subgroup.mem_inf]
        refine ⟨?_, ha⟩
        have hh := OMA.P2008.memN.mp han
        rw [OMA.P2008.memN]
        intro y
        rw [Subgroup.mem_inf, Subgroup.mem_inf]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(hh y).mp h1, hA.conj_mem y h2 a⟩
        · rintro ⟨h1, h2⟩
          refine ⟨(hh y).mpr h1, ?_⟩
          have := hA.conj_mem _ h2 a⁻¹
          have e : a⁻¹ * (a * y * a⁻¹) * a⁻¹⁻¹ = y := by group
          rwa [e] at this
      exact Subgroup.mul_mem_sup haN hb
    · exact sup_le NnormH BnormH
