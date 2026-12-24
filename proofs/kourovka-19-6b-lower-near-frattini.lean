import OMAStatements.S_kourovka_19_6b_lower_near_frattini
import Mathlib.Tactic

open Monoid

namespace K196

variable {A : Fin 2 → Type} [∀ i, Group (A i)] {H : Type} [Group H] {φ : ∀ i, H →* A i}

inductive W (M : Subgroup (PushoutI φ)) : PushoutI φ → PushoutI φ → Prop
  | base (s : PushoutI φ) (b : A 1) : W M s (PushoutI.of 1 b)
  | step (s γ : PushoutI φ) (a : A 0) (b : A 1) : W M s γ → s * γ ∉ M →
      W M s (γ * PushoutI.of 0 a * PushoutI.of 1 b)

theorem W.mul_right {M : Subgroup (PushoutI φ)} {s γ : PushoutI φ} (h : W M s γ) (b : A 1) :
    W M s (γ * PushoutI.of 1 b) := by
  cases h with
  | base b' =>
    rw [← map_mul]; exact W.base _ _
  | step γ₀ a b' h₀ hn =>
    rw [mul_assoc, ← map_mul]; exact W.step _ _ _ _ h₀ hn

theorem W.comp {M : Subgroup (PushoutI φ)} {s γ γ' : PushoutI φ} (h : W M s γ)
    (h' : W M (s * γ) γ') : W M s (γ * γ') := by
  induction h' with
  | base b => exact h.mul_right b
  | step γ₀ a b h₀ hn ih =>
    have := W.step s (γ * γ₀) a b ih (by rwa [← mul_assoc])
    simpa [mul_assoc] using this

theorem W.translate {M : Subgroup (PushoutI φ)} {s γ n : PushoutI φ} (hn : n ∈ M)
    (h : W M s γ) : W M (n * s) γ := by
  induction h with
  | base b => exact W.base _ _
  | step γ₀ a b h₀ hn' ih =>
    refine W.step _ _ _ _ ih ?_
    intro hc
    apply hn'
    have := M.mul_mem (M.inv_mem hn) hc
    simpa [mul_assoc] using this

theorem W.left_step {M : Subgroup (PushoutI φ)} {s γ : PushoutI φ} (b : A 1) (a : A 0)
    (h : W M (s * PushoutI.of 1 b * PushoutI.of 0 a) γ) (hb : s * PushoutI.of 1 b ∉ M) :
    W M s (PushoutI.of 1 b * PushoutI.of 0 a * γ) := by
  induction h with
  | base b' => exact W.step _ _ _ _ (W.base _ _) hb
  | step γ₀ a' b' h₀ hn ih =>
    have := W.step s (PushoutI.of 1 b * PushoutI.of 0 a * γ₀) a' b' ih
      (by simpa [mul_assoc] using hn)
    simpa [mul_assoc] using this

theorem W.reverse {M : Subgroup (PushoutI φ)} (hA : (PushoutI.of (φ := φ) 0).range ≤ M)
    {s γ : PushoutI φ} (h : W M s γ) : W M (s * γ) γ⁻¹ := by
  induction h with
  | base b => rw [← map_inv]; exact W.base _ _
  | step γ₀ a b h₀ hn ih =>
    have e : (γ₀ * PushoutI.of 0 a * PushoutI.of 1 b)⁻¹
        = PushoutI.of 1 b⁻¹ * PushoutI.of 0 a⁻¹ * γ₀⁻¹ := by
      simp [mul_assoc]
    rw [e]
    apply W.left_step
    · have : s * (γ₀ * PushoutI.of 0 a * PushoutI.of 1 b) * PushoutI.of 1 b⁻¹ * PushoutI.of 0 a⁻¹
          = s * γ₀ := by simp [mul_assoc]
      rw [this]; exact ih
    · intro hc
      apply hn
      have h1 : s * (γ₀ * PushoutI.of 0 a * PushoutI.of 1 b) * PushoutI.of 1 b⁻¹
          = s * γ₀ * PushoutI.of 0 a := by simp [mul_assoc]
      rw [h1] at hc
      have := M.mul_mem hc (M.inv_mem (hA ⟨a, rfl⟩))
      simpa [mul_assoc] using this

def Ksub (N : Subgroup (PushoutI φ)) [N.Normal] (M : Subgroup (PushoutI φ)) (hNM : N ≤ M)
    (hA : (PushoutI.of (φ := φ) 0).range ≤ M) (t : PushoutI φ) : Subgroup (PushoutI φ) where
  carrier := {γ | γ ∈ N ∧ W M t⁻¹ γ}
  one_mem' := ⟨N.one_mem, by simpa using W.base (M := M) t⁻¹ (1 : A 1)⟩
  mul_mem' := by
    rintro γ γ' ⟨hγ, hw⟩ ⟨hγ', hw'⟩
    refine ⟨N.mul_mem hγ hγ', hw.comp ?_⟩
    have hn : t⁻¹ * γ * t ∈ M := hNM (by
      have := ‹N.Normal›.conj_mem γ hγ t⁻¹
      simpa using this)
    have := W.translate hn hw'
    simpa [mul_assoc] using this
  inv_mem' := by
    rintro γ ⟨hγ, hw⟩
    refine ⟨N.inv_mem hγ, ?_⟩
    have h1 := W.reverse hA hw
    have hn : t⁻¹ * γ⁻¹ * t ∈ M := hNM (by
      have := ‹N.Normal›.conj_mem γ⁻¹ (N.inv_mem hγ) t⁻¹
      simpa using this)
    have := W.translate hn h1
    simpa [mul_assoc] using this

def GenS (N : Subgroup (PushoutI φ)) : Set (PushoutI φ) :=
  {g | (∃ b : A 1, g = PushoutI.of 1 b ∧ g ∈ N) ∨
       (∃ (b : A 1) (a : A 0), PushoutI.of (φ := φ) 0 a ∈ N ∧
          g = PushoutI.of 1 b * PushoutI.of 0 a * (PushoutI.of 1 b)⁻¹)}

theorem GenS_subset (N : Subgroup (PushoutI φ)) [hN : N.Normal] : GenS N ⊆ (N : Set (PushoutI φ)) := by
  rintro g (⟨b, rfl, hb⟩ | ⟨b, a, ha, rfl⟩)
  · exact hb
  · exact hN.conj_mem _ ha _

theorem conjB_mem (N : Subgroup (PushoutI φ)) [hN : N.Normal] (b' : A 1) (m : PushoutI φ)
    (hm : m ∈ Subgroup.closure (GenS N)) :
    PushoutI.of 1 b' * m * (PushoutI.of 1 b')⁻¹ ∈ Subgroup.closure (GenS N) := by
  induction hm using Subgroup.closure_induction with
  | mem g hg =>
    apply Subgroup.subset_closure
    rcases hg with (⟨b, rfl, hb⟩ | ⟨b, a, ha, rfl⟩)
    · left
      refine ⟨b' * b * b'⁻¹, by simp, hN.conj_mem _ hb _⟩
    · right
      refine ⟨b' * b, a, ha, by simp [mul_assoc]⟩
  | one => simp
  | mul x y _ _ hx hy =>
    have := Subgroup.mul_mem _ hx hy
    simpa [mul_assoc] using this
  | inv x _ hx =>
    have := Subgroup.inv_mem _ hx
    simpa [mul_assoc] using this

theorem of0_decomp (N : Subgroup (PushoutI φ)) [hN : N.Normal]
    (hAN : (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N) (a : A 0) :
    ∃ (h : H) (a' : A 0), PushoutI.of (φ := φ) 0 a' ∈ N ∧
      PushoutI.of (φ := φ) 0 a = PushoutI.base φ h * PushoutI.of 0 a' := by
  have := hAN ⟨a, rfl⟩
  rw [Subgroup.mem_sup_of_normal_right] at this
  obtain ⟨y, ⟨h, rfl⟩, z, hz, hyz⟩ := this
  refine ⟨h, (φ 0 h)⁻¹ * a, ?_, ?_⟩
  · have : PushoutI.of (φ := φ) 0 ((φ 0 h)⁻¹ * a) = z := by
      rw [map_mul, map_inv, PushoutI.of_apply_eq_base, ← hyz]; simp
    rw [this]; exact hz
  · rw [map_mul, map_inv, PushoutI.of_apply_eq_base]; simp

theorem closure_GenS_normal (N : Subgroup (PushoutI φ)) [hN : N.Normal]
    (hAN : (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N) :
    (Subgroup.closure (GenS N)).Normal := by
  constructor
  intro m hm g
  induction g using PushoutI.induction_on generalizing m with
  | of i g =>
    match i with
    | 0 =>
      obtain ⟨h, a', ha', e⟩ := of0_decomp N hAN g
      have hn : PushoutI.of (φ := φ) 0 a' ∈ Subgroup.closure (GenS N) := by
        apply Subgroup.subset_closure
        right
        exact ⟨1, a', ha', by simp⟩
      have h1 : PushoutI.of (φ := φ) 0 a' * m * (PushoutI.of (φ := φ) 0 a')⁻¹ ∈
          Subgroup.closure (GenS N) :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hn hm) (Subgroup.inv_mem _ hn)
      have h2 := conjB_mem N (φ 1 h) _ h1
      rw [e, ← PushoutI.of_apply_eq_base φ 1]
      simpa [mul_assoc] using h2
    | 1 => exact conjB_mem N g m hm
  | base h =>
    rw [← PushoutI.of_apply_eq_base φ 1]
    exact conjB_mem N _ m hm
  | mul x y hx hy =>
    have := hx _ (hy _ hm)
    simpa [mul_assoc] using this

theorem exists_B_mul (N : Subgroup (PushoutI φ)) [hN : N.Normal]
    (hAN : (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N) (g : PushoutI φ) :
    ∃ b : A 1, (PushoutI.of 1 b)⁻¹ * g ∈ Subgroup.closure (GenS N) := by
  have hnorm := closure_GenS_normal N hAN
  induction g using PushoutI.induction_on with
  | of i g =>
    match i with
    | 0 =>
      obtain ⟨h, a', ha', e⟩ := of0_decomp N hAN g
      refine ⟨φ 1 h, ?_⟩
      rw [e, PushoutI.of_apply_eq_base]
      simp only [inv_mul_cancel_left]
      apply Subgroup.subset_closure
      right
      exact ⟨1, a', ha', by simp⟩
    | 1 => exact ⟨g, by simp⟩
  | base h =>
    refine ⟨φ 1 h, ?_⟩
    rw [PushoutI.of_apply_eq_base]; simp
  | mul x y hx hy =>
    obtain ⟨b₁, h₁⟩ := hx
    obtain ⟨b₂, h₂⟩ := hy
    refine ⟨b₁ * b₂, ?_⟩
    have h3 := hnorm.conj_mem _ h₁ (PushoutI.of 1 b₂)⁻¹
    have := Subgroup.mul_mem _ h3 h₂
    have e : (PushoutI.of (φ := φ) 1 (b₁ * b₂))⁻¹ * (x * y) =
        (PushoutI.of 1 b₂)⁻¹ * ((PushoutI.of 1 b₁)⁻¹ * x) * (PushoutI.of 1 b₂)⁻¹⁻¹ *
          ((PushoutI.of 1 b₂)⁻¹ * y) := by
      simp [mul_assoc]
    rw [e]; exact this

theorem le_closure_GenS (N : Subgroup (PushoutI φ)) [hN : N.Normal]
    (hAN : (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N) :
    N ≤ Subgroup.closure (GenS N) := by
  intro n hn
  obtain ⟨b, hb⟩ := exists_B_mul N hAN n
  have hle : Subgroup.closure (GenS N) ≤ N := (Subgroup.closure_le N).2 (GenS_subset N)
  have hbN : PushoutI.of (φ := φ) 1 b ∈ N := by
    have := N.mul_mem hn (N.inv_mem (hle hb))
    simpa using this
  have hbS : PushoutI.of (φ := φ) 1 b ∈ Subgroup.closure (GenS N) :=
    Subgroup.subset_closure (Or.inl ⟨b, rfl, hbN⟩)
  have := Subgroup.mul_mem _ hbS hb
  simpa using this

theorem N_le_K_sup (N : Subgroup (PushoutI φ)) [hN : N.Normal] (M : Subgroup (PushoutI φ))
    (hNM : N ≤ M) (hA : (PushoutI.of (φ := φ) 0).range ≤ M)
    (hAN : (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N)
    (t x : PushoutI φ) (hx : W M t⁻¹ x⁻¹) (hmv : t⁻¹ * x⁻¹ * t ∉ M) :
    N ≤ Ksub N M hNM hA t ⊔ Subgroup.zpowers x := by
  refine (le_closure_GenS N hAN).trans ((Subgroup.closure_le _).2 ?_)
  rintro g (⟨b, rfl, hb⟩ | ⟨b, a, ha, rfl⟩)
  · exact Subgroup.mem_sup_left ⟨hb, W.base _ _⟩
  · have hgN : PushoutI.of (φ := φ) 1 b * PushoutI.of 0 a * (PushoutI.of 1 b)⁻¹ ∈ N :=
      hN.conj_mem _ ha _
    by_cases hb : t⁻¹ * PushoutI.of (φ := φ) 1 b ∈ M
    ·
      set g := PushoutI.of (φ := φ) 1 b * PushoutI.of 0 a * (PushoutI.of 1 b)⁻¹ with hg
      have hkN : x⁻¹ * g * x ∈ N := by
        have := hN.conj_mem _ hgN x⁻¹
        simpa using this
      have hb' : t⁻¹ * x⁻¹ * PushoutI.of (φ := φ) 1 b ∉ M := by
        intro hc
        apply hmv
        have := M.mul_mem hc (M.inv_mem hb)
        simpa [mul_assoc] using this
      have hg' : W M (t⁻¹ * x⁻¹) g := by
        have := W.step (t⁻¹ * x⁻¹) (PushoutI.of (φ := φ) 1 b) a b⁻¹ (W.base _ b) hb'
        simpa [hg] using this
      have hrev : W M (t⁻¹ * x⁻¹) x := by
        have := W.reverse hA hx
        simpa using this
      have hn : t⁻¹ * (x⁻¹ * g * x) * t ∈ M := hNM (by
        have := hN.conj_mem _ hkN t⁻¹
        simpa using this)
      have hx'' : W M (t⁻¹ * (x⁻¹ * g)) x := by
        have := W.translate hn hrev
        simpa [mul_assoc] using this
      have hk : x⁻¹ * g * x ∈ Ksub N M hNM hA t := ⟨hkN, (hx.comp hg').comp hx''⟩
      have e : g = x * (x⁻¹ * g * x) * x⁻¹ := by simp [mul_assoc]
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) (Subgroup.mem_sup_left hk))
        (Subgroup.inv_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)))
    · refine Subgroup.mem_sup_left ⟨hgN, ?_⟩
      have := W.step t⁻¹ (PushoutI.of (φ := φ) 1 b) a b⁻¹ (W.base _ b) hb
      simpa using this

inductive SB : PushoutI φ → Prop
  | one (b : A 1) (hb : b ∉ (φ 1).range) : SB (PushoutI.of 1 b)
  | snoc (g : PushoutI φ) (a : A 0) (b : A 1) (ha : a ∉ (φ 0).range) (hb : b ∉ (φ 1).range) :
      SB g → SB (g * PushoutI.of 0 a * PushoutI.of 1 b)

def Inv (g : PushoutI φ) : Prop :=
  (∃ b : A 1, g = PushoutI.of 1 b) ∨
  (∃ (g₁ : PushoutI φ) (a : A 0) (b : A 1), SB g₁ ∧ a ∉ (φ 0).range ∧
      g = g₁ * PushoutI.of 0 a * PushoutI.of 1 b)

theorem SB.inv_mul {g : PushoutI φ} (h : SB g) (c : A 1) : Inv (g * PushoutI.of 1 c) := by
  cases h with
  | one b hb => left; exact ⟨b * c, by simp⟩
  | snoc g₀ a b ha hb h₀ => right; exact ⟨g₀, a, b * c, h₀, ha, by simp [mul_assoc]⟩

theorem Inv.step {M : Subgroup (PushoutI φ)} (hbase : (PushoutI.base φ).range ≤ M)
    {g : PushoutI φ} (h : Inv g) (hg : g ∉ M) (a : A 0) (b : A 1) :
    Inv (g * PushoutI.of 0 a * PushoutI.of 1 b) := by
  by_cases ha : a ∈ (φ 0).range
  · obtain ⟨h₀, rfl⟩ := ha
    rcases h with (⟨b', rfl⟩ | ⟨g₁, a₁, b', hs, ha₁, rfl⟩)
    · left
      refine ⟨b' * φ 1 h₀ * b, ?_⟩
      rw [PushoutI.of_apply_eq_base, ← PushoutI.of_apply_eq_base φ 1]; simp
    · right
      refine ⟨g₁, a₁, b' * φ 1 h₀ * b, hs, ha₁, ?_⟩
      rw [PushoutI.of_apply_eq_base, ← PushoutI.of_apply_eq_base φ 1]; simp [mul_assoc]
  · rcases h with (⟨b', rfl⟩ | ⟨g₁, a₁, b', hs, ha₁, rfl⟩)
    · right
      have hb' : b' ∉ (φ 1).range := by
        rintro ⟨h₀, rfl⟩
        apply hg
        rw [PushoutI.of_apply_eq_base]
        exact hbase ⟨h₀, rfl⟩
      exact ⟨_, a, b, SB.one b' hb', ha, rfl⟩
    · by_cases hb' : b' ∈ (φ 1).range
      · obtain ⟨h₀, rfl⟩ := hb'
        by_cases ha' : a₁ * φ 0 h₀ * a ∈ (φ 0).range
        · obtain ⟨h₁, e₁⟩ := ha'
          have := hs.inv_mul (φ 1 h₁ * b)
          have e : g₁ * PushoutI.of 0 a₁ * PushoutI.of 1 (φ 1 h₀) * PushoutI.of 0 a * PushoutI.of 1 b
              = g₁ * PushoutI.of 1 (φ 1 h₁ * b) := by
            rw [map_mul, PushoutI.of_apply_eq_base φ 1 h₁, ← PushoutI.of_apply_eq_base φ 0 h₁, e₁,
              PushoutI.of_apply_eq_base φ 1 h₀, ← PushoutI.of_apply_eq_base φ 0 h₀]
            simp [mul_assoc]
          rw [e]; exact this
        · right
          refine ⟨g₁, a₁ * φ 0 h₀ * a, b, hs, ha', ?_⟩
          rw [PushoutI.of_apply_eq_base φ 1 h₀, ← PushoutI.of_apply_eq_base φ 0 h₀]
          simp [mul_assoc]
      · right
        exact ⟨_, a, b, SB.snoc g₁ a₁ b' ha₁ hb' hs, ha, rfl⟩

theorem W.inv {M : Subgroup (PushoutI φ)} (hbase : (PushoutI.base φ).range ≤ M)
    {s γ : PushoutI φ} (h : W M s γ) (hs : ∃ b : A 1, s = PushoutI.of 1 b) : Inv (s * γ) := by
  induction h with
  | base b =>
    obtain ⟨b₀, rfl⟩ := hs
    left; exact ⟨b₀ * b, by simp⟩
  | step γ₀ a b h₀ hn ih =>
    have := ih.step hbase hn a b
    simpa [mul_assoc] using this

theorem neWord_not_mem_base (hφ : ∀ i, Function.Injective (φ i)) {i j : Fin 2}
    (w : CoprodI.NeWord A i j) (hw : ∀ l ∈ w.toList, l.2 ∉ (φ l.1).range) :
    PushoutI.ofCoprodI w.prod ∉ (PushoutI.base φ).range := by
  intro hc
  have hred : PushoutI.Reduced φ w.toWord := hw
  have := PushoutI.Reduced.eq_empty_of_mem_range hφ hred hc
  have h2 : w.toWord.toList = [] := by rw [this]; rfl
  have h3 := w.toList_head?
  have h4 : w.toWord.toList = w.toList := rfl
  rw [h4] at h2
  rw [h2] at h3
  simp at h3

theorem SB.exists_neWord {g : PushoutI φ} (h : SB g) :
    ∃ w : CoprodI.NeWord A 1 1, (∀ l ∈ w.toList, l.2 ∉ (φ l.1).range) ∧
      PushoutI.ofCoprodI w.prod = g := by
  induction h with
  | one b hb =>
    have hb1 : b ≠ 1 := by rintro rfl; exact hb (one_mem _)
    refine ⟨CoprodI.NeWord.singleton b hb1, ?_, by simp⟩
    intro l hl
    simp [CoprodI.NeWord.toList] at hl
    subst hl
    exact hb
  | snoc g₀ a b ha hb h₀ ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    have ha1 : a ≠ 1 := by rintro rfl; exact ha (one_mem _)
    have hb1 : b ≠ 1 := by rintro rfl; exact hb (one_mem _)
    refine ⟨(w.append (by decide) (CoprodI.NeWord.singleton a ha1)).append (by decide)
      (CoprodI.NeWord.singleton b hb1), ?_, by simp⟩
    intro l hl
    simp only [CoprodI.NeWord.toList, List.mem_append, List.mem_singleton] at hl
    rcases hl with ((hl | rfl) | rfl)
    · exact hw l hl
    · exact ha
    · exact hb

theorem not_inv_of0_mul (hφ : ∀ i, Function.Injective (φ i)) (a' : A 0) (ha' : a' ∉ (φ 0).range)
    (b₀ : A 1) : ¬ Inv (PushoutI.of (φ := φ) 0 a' * PushoutI.of 1 b₀) := by
  have ha1 : a'⁻¹ ≠ 1 := by
    intro h; apply ha'; rw [inv_eq_one.mp h]; exact one_mem _
  have ha'inv : a'⁻¹ ∉ (φ 0).range := fun h => ha' (by simpa using (φ 0).range.inv_mem h)
  rintro (⟨b, e⟩ | ⟨g₁, a, b, hs, ha, e⟩)
  · have h1 : PushoutI.of (φ := φ) 0 a' = PushoutI.of 1 (b * b₀⁻¹) := by
      rw [map_mul, ← e]; simp
    have h2 : PushoutI.of (φ := φ) 0 a' ∈ (PushoutI.of (φ := φ) 0).range ⊓
        (PushoutI.of (φ := φ) 1).range := ⟨⟨a', rfl⟩, ⟨_, h1.symm⟩⟩
    rw [PushoutI.inf_of_range_eq_base_range hφ (by decide)] at h2
    obtain ⟨h, hh⟩ := h2
    rw [← PushoutI.of_apply_eq_base φ 0] at hh
    exact ha' ⟨h, PushoutI.of_injective hφ 0 hh⟩
  · obtain ⟨w, hw, rfl⟩ := hs.exists_neWord
    have ha1' : a ≠ 1 := by rintro rfl; exact ha (one_mem _)

    let W1 : CoprodI.NeWord A 0 0 :=
      ((CoprodI.NeWord.singleton a'⁻¹ ha1).append (by decide) w).append (by decide)
        (CoprodI.NeWord.singleton a ha1')
    have hW1 : ∀ l ∈ W1.toList, l.2 ∉ (φ l.1).range := by
      intro l hl
      simp only [W1, CoprodI.NeWord.toList, List.mem_append, List.mem_singleton] at hl
      rcases hl with ((rfl | hl) | rfl)
      · exact ha'inv
      · exact hw l hl
      · exact ha
    have hprod : PushoutI.ofCoprodI W1.prod = PushoutI.of (φ := φ) 1 (b₀ * b⁻¹) := by
      have : PushoutI.ofCoprodI W1.prod =
          (PushoutI.of (φ := φ) 0 a')⁻¹ * PushoutI.ofCoprodI w.prod * PushoutI.of 0 a := by
        simp [W1]
      rw [this, map_mul, map_inv]
      have e' : PushoutI.ofCoprodI w.prod * PushoutI.of (φ := φ) 0 a =
          PushoutI.of 0 a' * PushoutI.of 1 b₀ * (PushoutI.of 1 b)⁻¹ := by
        rw [e]; simp [mul_assoc]
      rw [mul_assoc, e']; simp [mul_assoc]
    by_cases hc : b₀ * b⁻¹ ∈ (φ 1).range
    · obtain ⟨h, hh⟩ := hc
      apply neWord_not_mem_base hφ W1 hW1
      rw [hprod, ← hh, PushoutI.of_apply_eq_base]
      exact ⟨h, rfl⟩
    · have hc1 : (b₀ * b⁻¹)⁻¹ ≠ 1 := by
        intro h; apply hc; rw [inv_eq_one.mp h]; exact one_mem _
      have hcinv : (b₀ * b⁻¹)⁻¹ ∉ (φ 1).range := fun h => hc (by simpa using (φ 1).range.inv_mem h)
      let W2 : CoprodI.NeWord A 0 1 := W1.append (by decide) (CoprodI.NeWord.singleton _ hc1)
      have hW2 : ∀ l ∈ W2.toList, l.2 ∉ (φ l.1).range := by
        intro l hl
        simp only [W2, CoprodI.NeWord.toList, List.mem_append, List.mem_singleton] at hl
        rcases hl with (hl | rfl)
        · exact hW1 l (by simpa [W1, CoprodI.NeWord.toList] using hl)
        · exact hcinv
      apply neWord_not_mem_base hφ W2 hW2
      have : PushoutI.ofCoprodI (φ := φ) W2.prod = 1 := by
        have : PushoutI.ofCoprodI (φ := φ) W2.prod =
            PushoutI.ofCoprodI W1.prod * PushoutI.of (φ := φ) 1 (b₀ * b⁻¹)⁻¹ := by
          simp [W2]
        rw [this, hprod, ← map_mul]; simp
      rw [this]; exact one_mem _

theorem Ksub_index_zero (hφ : ∀ i, Function.Injective (φ i)) (hns : ¬ Function.Surjective (φ 0))
    (N : Subgroup (PushoutI φ)) [hN : N.Normal]
    (hAN : (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N)
    (hI : ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N')
    (t : PushoutI φ) :
    (Ksub N ((PushoutI.base φ).range ⊔ N) le_sup_right hAN t).index = 0 := by
  by_contra hne
  set K := Ksub N ((PushoutI.base φ).range ⊔ N) le_sup_right hAN t with hK
  haveI : K.FiniteIndex := ⟨hne⟩
  have hN' : K.normalCore.Normal := Subgroup.normalCore_normal K
  have hfi : K.normalCore.FiniteIndex := inferInstance
  have hAN' := hI K.normalCore hN' hfi
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A 0, a₀ ∉ (φ 0).range := by
    by_contra h
    push_neg at h
    exact hns (fun a => h a)
  obtain ⟨h, a', ha', e⟩ := of0_decomp K.normalCore hAN' a₀
  have ha'r : a' ∉ (φ 0).range := by
    rintro ⟨h', rfl⟩
    apply ha₀
    refine ⟨h * h', PushoutI.of_injective hφ 0 ?_⟩
    rw [e, map_mul, map_mul, PushoutI.of_apply_eq_base]
  obtain ⟨b₀, hb₀⟩ := exists_B_mul N hAN t
  have hb₀N : (PushoutI.of (φ := φ) 1 b₀)⁻¹ * t ∈ N :=
    (Subgroup.closure_le N).2 (GenS_subset N) hb₀
  have hb₀M : t⁻¹ * PushoutI.of (φ := φ) 1 b₀ ∈ (PushoutI.base φ).range ⊔ N := by
    apply (le_sup_right : N ≤ (PushoutI.base φ).range ⊔ N)
    have := N.inv_mem hb₀N
    simpa using this
  have hk : PushoutI.of (φ := φ) 1 b₀ * PushoutI.of 0 a' * (PushoutI.of 1 b₀)⁻¹ ∈ K :=
    Subgroup.normalCore_le K (hN'.conj_mem _ ha' _)
  have hw : W ((PushoutI.base φ).range ⊔ N) t⁻¹
      (PushoutI.of (φ := φ) 1 b₀ * PushoutI.of 0 a' * (PushoutI.of 1 b₀)⁻¹) := hk.2
  have hw2 : W ((PushoutI.base φ).range ⊔ N) (PushoutI.of (φ := φ) 1 b₀⁻¹)
      (PushoutI.of (φ := φ) 1 b₀ * PushoutI.of 0 a' * (PushoutI.of 1 b₀)⁻¹) := by
    have := W.translate (Subgroup.inv_mem _ hb₀M) hw
    simpa using this
  have hinv := hw2.inv le_sup_left ⟨b₀⁻¹, rfl⟩
  have e2 : PushoutI.of (φ := φ) 1 b₀⁻¹ *
      (PushoutI.of (φ := φ) 1 b₀ * PushoutI.of 0 a' * (PushoutI.of 1 b₀)⁻¹)
      = PushoutI.of 0 a' * PushoutI.of 1 b₀⁻¹ := by simp [mul_assoc]
  rw [e2] at hinv
  exact not_inv_of0_mul hφ a' ha'r b₀⁻¹ hinv

theorem caseI_core (hφ : ∀ i, Function.Injective (φ i)) (hns : ¬ Function.Surjective (φ 0))
    (hI : ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N')
    (N : Subgroup (PushoutI φ)) [hN : N.Normal] [hNf : N.FiniteIndex] (t x : PushoutI φ)
    (hx : W ((PushoutI.base φ).range ⊔ N) t⁻¹ x⁻¹)
    (hmv : t⁻¹ * x⁻¹ * t ∉ (PushoutI.base φ).range ⊔ N) :
    ∃ K : Subgroup (PushoutI φ), K.index = 0 ∧ (K ⊔ Subgroup.zpowers x).index ≠ 0 := by
  have hAN := hI N hN hNf
  refine ⟨Ksub N _ le_sup_right hAN t, Ksub_index_zero hφ hns N hAN hI t, ?_⟩
  have hle := N_le_K_sup N _ le_sup_right hAN hAN t x hx hmv
  have : (Ksub N _ le_sup_right hAN t ⊔ Subgroup.zpowers x).FiniteIndex :=
    Subgroup.finiteIndex_of_le hle
  exact this.index_ne_zero

theorem exists_prefix_finset (g : PushoutI φ) :
    ∃ P : Finset (PushoutI φ), ∀ (M : Subgroup (PushoutI φ)) (s : PushoutI φ),
      (∀ p ∈ P, s * p ∉ M) → W M s g := by
  classical
  induction g using PushoutI.induction_on with
  | of i g =>
    match i with
    | 0 =>
      refine ⟨{1}, fun M s h => ?_⟩
      have := W.step s (PushoutI.of (φ := φ) 1 1) g 1 (W.base _ _) (by simpa using h 1 (by simp))
      simpa using this
    | 1 => exact ⟨∅, fun M s _ => W.base _ _⟩
  | base h =>
    refine ⟨∅, fun M s _ => ?_⟩
    rw [← PushoutI.of_apply_eq_base φ 1]
    exact W.base _ _
  | mul x y hx hy =>
    obtain ⟨P₁, h₁⟩ := hx
    obtain ⟨P₂, h₂⟩ := hy
    refine ⟨P₁ ∪ P₂.image (fun p => x * p), fun M s h => ?_⟩
    refine (h₁ M s (fun p hp => h p (Finset.mem_union_left _ hp))).comp (h₂ M (s * x) ?_)
    intro p hp
    have := h (x * p) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    simpa [mul_assoc] using this

theorem caseI_of_counting (hφ : ∀ i, Function.Injective (φ i)) (hns : ¬ Function.Surjective (φ 0))
    (hI : ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N')
    (x : PushoutI φ)
    (hcount : ∀ P : Finset (PushoutI φ), ∃ N : Subgroup (PushoutI φ), N.Normal ∧ N.FiniteIndex ∧
      ∃ t : PushoutI φ, t⁻¹ * x⁻¹ * t ∉ (PushoutI.base φ).range ⊔ N ∧
        ∀ p ∈ P, t⁻¹ * p ∉ (PushoutI.base φ).range ⊔ N) :
    x ∉ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) := by
  obtain ⟨P, hP⟩ := exists_prefix_finset (φ := φ) x⁻¹
  obtain ⟨N, hN, hNf, t, hmv, hav⟩ := hcount P
  obtain ⟨K, hK0, hK1⟩ := caseI_core hφ hns hI N t x (hP _ _ hav) hmv
  intro hx
  exact hK1 (hx K hK0)

def Red (i j : Fin 2) (g : PushoutI φ) : Prop :=
  ∃ w : CoprodI.NeWord A i j, (∀ l ∈ w.toList, l.2 ∉ (φ l.1).range) ∧
    PushoutI.ofCoprodI w.prod = g

theorem Red.single {i : Fin 2} {x : A i} (hx : x ∉ (φ i).range) :
    Red (φ := φ) i i (PushoutI.of i x) := by
  have hx1 : x ≠ 1 := by rintro rfl; exact hx (one_mem _)
  refine ⟨CoprodI.NeWord.singleton x hx1, ?_, by simp⟩
  intro l hl
  simp [CoprodI.NeWord.toList] at hl
  subst hl
  exact hx

theorem Red.append {i j k l : Fin 2} {g g' : PushoutI φ} (h : Red i j g) (hne : j ≠ k)
    (h' : Red k l g') : Red i l (g * g') := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  refine ⟨w.append hne w', ?_, by simp⟩
  intro x hx
  simp only [CoprodI.NeWord.toList, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hw x hx
  · exact hw' x hx

theorem Red.not_mem_base (hφ : ∀ i, Function.Injective (φ i)) {i j : Fin 2} {g : PushoutI φ}
    (h : Red i j g) : g ∉ (PushoutI.base φ).range := by
  obtain ⟨w, hw, rfl⟩ := h
  exact neWord_not_mem_base hφ w hw

theorem Red.ne_one (hφ : ∀ i, Function.Injective (φ i)) {i j : Fin 2} {g : PushoutI φ}
    (h : Red i j g) : g ≠ 1 := by
  rintro rfl
  exact h.not_mem_base hφ (one_mem _)

theorem Red.inv_aux {i j : Fin 2} (w : CoprodI.NeWord A i j)
    (hw : ∀ l ∈ w.toList, l.2 ∉ (φ l.1).range) :
    Red (φ := φ) j i (PushoutI.ofCoprodI w.prod)⁻¹ := by
  induction w with
  | singleton x hx1 =>
    have hx : x ∉ (φ _).range := hw ⟨_, x⟩ (by simp [CoprodI.NeWord.toList])
    have h2 : x⁻¹ ∉ (φ _).range := fun h => hx (by simpa using (φ _).range.inv_mem h)
    simpa using Red.single (φ := φ) h2
  | append w₁ hne w₂ ih₁ ih₂ =>
    have h1 := ih₁ (fun l hl => hw l (by simp [CoprodI.NeWord.toList, hl]))
    have h2 := ih₂ (fun l hl => hw l (by simp [CoprodI.NeWord.toList, hl]))
    have := h2.append hne.symm h1
    simpa using this

theorem Red.inv {i j : Fin 2} {g : PushoutI φ} (h : Red i j g) : Red j i g⁻¹ := by
  obtain ⟨w, hw, rfl⟩ := h
  exact Red.inv_aux w hw

theorem SB.red {g : PushoutI φ} (h : SB g) : Red 1 1 g := h.exists_neWord

theorem Red.not_mem_of0_of_start (hφ : ∀ i, Function.Injective (φ i)) {j : Fin 2}
    {g : PushoutI φ} (h : Red 1 j g) : g ∉ (PushoutI.of (φ := φ) 0).range := by
  rintro ⟨α, rfl⟩
  by_cases hα : α ∈ (φ 0).range
  · obtain ⟨h₀, rfl⟩ := hα
    exact h.not_mem_base hφ ⟨h₀, (PushoutI.of_apply_eq_base φ 0 h₀).symm⟩
  · have hα' : α⁻¹ ∉ (φ 0).range := fun hh => hα (by simpa using (φ 0).range.inv_mem hh)
    have := (Red.single (φ := φ) hα').append (by decide) h
    apply this.not_mem_base hφ
    simp

theorem Red.not_mem_of0_of_end (hφ : ∀ i, Function.Injective (φ i)) {i : Fin 2}
    {g : PushoutI φ} (h : Red i 1 g) : g ∉ (PushoutI.of (φ := φ) 0).range := by
  intro hg
  have := h.inv.not_mem_of0_of_start hφ
  exact this ((PushoutI.of (φ := φ) 0).range.inv_mem hg)

section Free

variable (aa : Fin 2 → A 0) (σ : PushoutI φ)

def gen (i : Fin 2) (ε : Bool) : PushoutI φ :=
  if ε then PushoutI.of 0 (aa i) * σ * PushoutI.of 0 (aa i)⁻¹ * σ⁻¹
  else σ * PushoutI.of 0 (aa i) * σ⁻¹ * PushoutI.of 0 (aa i)⁻¹

theorem gen_false (i : Fin 2) : gen aa σ i false = (gen aa σ i true)⁻¹ := by
  simp [gen, mul_assoc]

def RS (i : Fin 2) (ε : Bool) (P : PushoutI φ) : Prop :=
  if ε then ∃ (R : PushoutI φ) (i₀ : Fin 2), Red i₀ 1 R ∧ P = R * PushoutI.of 0 (aa i)⁻¹ * σ⁻¹
  else ∃ (R : PushoutI φ) (i₀ : Fin 2), Red i₀ 0 R ∧ P = R * σ⁻¹ * PushoutI.of 0 (aa i)⁻¹

variable {aa σ}

theorem RS_base (ha : ∀ i, aa i ∉ (φ 0).range) (hσ : Red 1 1 σ) (i : Fin 2) (ε : Bool) :
    RS aa σ i ε (gen aa σ i ε) := by
  cases ε
  · simp only [RS, gen, Bool.false_eq_true, if_false]
    exact ⟨σ * PushoutI.of 0 (aa i), 1, hσ.append (by decide) (Red.single (ha i)), rfl⟩
  · simp only [RS, gen, if_true]
    exact ⟨PushoutI.of 0 (aa i) * σ, 0, (Red.single (ha i)).append (by decide) hσ, rfl⟩

theorem RS_step (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ)
    {i i' : Fin 2} {ε ε' : Bool} {P : PushoutI φ} (h : RS aa σ i ε P)
    (hc : ¬(i' = i ∧ ε' = !ε)) : RS aa σ i' ε' (P * gen aa σ i' ε') := by
  have hai : ∀ i, (aa i)⁻¹ ∉ (φ 0).range := fun i hh =>
    ha i (by simpa using (φ 0).range.inv_mem hh)
  have hσi : Red 1 1 σ⁻¹ := hσ.inv
  cases ε <;> cases ε'
  ·
    simp only [RS, Bool.false_eq_true, if_false] at h ⊢
    obtain ⟨R, i₀, hR, rfl⟩ := h
    refine ⟨R * σ⁻¹ * PushoutI.of 0 (aa i)⁻¹ * σ * PushoutI.of 0 (aa i'), i₀, ?_, ?_⟩
    · exact (((hR.append (by decide) hσi).append (by decide) (Red.single (hai i))).append
        (by decide) hσ).append (by decide) (Red.single (ha i'))
    · simp [gen, mul_assoc]
  ·
    have hii : i ≠ i' := by
      rintro rfl
      exact hc ⟨rfl, rfl⟩
    simp only [RS, Bool.false_eq_true, if_false, if_true] at h ⊢
    obtain ⟨R, i₀, hR, rfl⟩ := h
    refine ⟨R * σ⁻¹ * PushoutI.of 0 ((aa i)⁻¹ * aa i') * σ, i₀, ?_, ?_⟩
    · exact ((hR.append (by decide) hσi).append (by decide) (Red.single (hne i i' hii))).append
        (by decide) hσ
    · simp [gen, mul_assoc]
  ·
    have hii : i ≠ i' := by
      rintro rfl
      exact hc ⟨rfl, rfl⟩
    simp only [RS, Bool.false_eq_true, if_false, if_true] at h ⊢
    obtain ⟨R, i₀, hR, rfl⟩ := h
    refine ⟨R * PushoutI.of 0 ((aa i)⁻¹ * aa i'), i₀, ?_, ?_⟩
    · exact hR.append (by decide) (Red.single (hne i i' hii))
    · simp [gen, mul_assoc]
  ·
    simp only [RS, if_true] at h ⊢
    obtain ⟨R, i₀, hR, rfl⟩ := h
    refine ⟨R * PushoutI.of 0 (aa i)⁻¹ * σ⁻¹ * PushoutI.of 0 (aa i') * σ, i₀, ?_, ?_⟩
    · exact (((hR.append (by decide) (Red.single (hai i))).append (by decide) hσi).append
        (by decide) (Red.single (ha i'))).append (by decide) hσ
    · simp [gen, mul_assoc]

theorem RS_ne_one (hφ : ∀ i, Function.Injective (φ i)) (ha : ∀ i, aa i ∉ (φ 0).range)
    (hσ : Red 1 1 σ) {i : Fin 2} {ε : Bool} {P : PushoutI φ} (h : RS aa σ i ε P) : P ≠ 1 := by
  have hai : ∀ i, (aa i)⁻¹ ∉ (φ 0).range := fun i hh =>
    ha i (by simpa using (φ 0).range.inv_mem hh)
  cases ε
  · simp only [RS, Bool.false_eq_true, if_false] at h
    obtain ⟨R, i₀, hR, rfl⟩ := h
    exact ((hR.append (by decide) hσ.inv).append (by decide) (Red.single (hai i))).ne_one hφ
  · simp only [RS, if_true] at h
    obtain ⟨R, i₀, hR, rfl⟩ := h
    exact ((hR.append (by decide) (Red.single (hai i))).append (by decide) hσ.inv).ne_one hφ

end Free

section Free2

variable {aa : Fin 2 → A 0} {σ : PushoutI φ}

theorem RS_pow (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ) (s : Bool)
    {i : Fin 2} {ε : Bool} {P : PushoutI φ} (h : RS aa σ i ε P)
    (hc : ¬((0 : Fin 2) = i ∧ s = !ε)) (n : ℕ) :
    RS aa σ 0 s (P * gen aa σ 0 s ^ (n + 1)) := by
  induction n with
  | zero => simpa using RS_step ha hne hσ h hc
  | succ n ih =>
    have := RS_step ha hne hσ (i' := 0) (ε' := s) ih (by simp)
    rw [pow_succ, ← mul_assoc]
    exact this

theorem RS_pow_base (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ) (s : Bool) (n : ℕ) :
    RS aa σ 0 s (gen aa σ 0 s ^ (n + 1)) := by
  induction n with
  | zero => simpa using RS_base ha hσ 0 s
  | succ n ih =>
    have := RS_step ha hne hσ (i' := 0) (ε' := s) ih (by simp)
    rw [pow_succ]
    exact this

theorem zpow_eq (n : ℤ) (hn : n ≠ 0) :
    ∃ (s : Bool) (k : ℕ), gen aa σ 0 true ^ n = gen aa σ 0 s ^ (k + 1) := by
  rcases n with (m | m)
  · rcases m with (_ | k)
    · exact absurd rfl hn
    · exact ⟨true, k, by simp [← zpow_natCast]⟩
  · exact ⟨false, m, by rw [zpow_negSucc, gen_false, inv_pow]⟩

theorem RS_zpow (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ)
    {ε : Bool} {P : PushoutI φ} (h : RS aa σ 1 ε P) {n : ℤ} (hn : n ≠ 0) :
    ∃ s, RS aa σ 0 s (P * gen aa σ 0 true ^ n) := by
  obtain ⟨s, k, e⟩ := zpow_eq (aa := aa) (σ := σ) n hn
  rw [e]
  exact ⟨s, RS_pow ha hne hσ s h (by simp) k⟩

theorem RS_zpow_base (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ)
    {n : ℤ} (hn : n ≠ 0) : ∃ s, RS aa σ 0 s (gen aa σ 0 true ^ n) := by
  obtain ⟨s, k, e⟩ := zpow_eq (aa := aa) (σ := σ) n hn
  rw [e]
  exact ⟨s, RS_pow_base ha hne hσ s k⟩

def FF (aa : Fin 2 → A 0) (σ : PushoutI φ) {k : ℕ} (i : Fin k) : PushoutI φ :=
  gen aa σ 0 true ^ (i.val + 1) * gen aa σ 1 true * gen aa σ 0 true ^ (i.val + 1)

def ex {k : ℕ} (x : Fin k × Bool) : ℤ :=
  if x.2 then ((x.1.val + 1 : ℕ) : ℤ) else -((x.1.val + 1 : ℕ) : ℤ)

theorem ex_ne_zero {k : ℕ} (x : Fin k × Bool) : ex x ≠ 0 := by
  rcases x with ⟨i, b⟩
  cases b <;> simp [ex] <;> omega

theorem ex_add_ne_zero {k : ℕ} (x y : Fin k × Bool) (h : x.1 = y.1 → x.2 = y.2) :
    ex x + ex y ≠ 0 := by
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  by_cases hij : i = j
  · subst hij
    have hbc : b = c := h rfl
    subst hbc
    cases b <;> simp [ex] <;> omega
  · have hv : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
    cases b <;> cases c <;> simp [ex] <;> omega

theorem val_eq {k : ℕ} (x : Fin k × Bool) :
    (cond x.2 (FF aa σ x.1) (FF aa σ x.1)⁻¹ : PushoutI φ) =
      gen aa σ 0 true ^ ex x * gen aa σ 1 x.2 * gen aa σ 0 true ^ ex x := by
  rcases x with ⟨i, b⟩
  cases b
  · simp only [cond_false, ex, Bool.false_eq_true, if_false, FF, zpow_neg, zpow_natCast,
      gen_false, mul_inv_rev, mul_assoc]
  · simp only [cond_true, ex, if_true, FF, zpow_natCast]

theorem chain_state (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ) {k : ℕ} :
    ∀ (L : List (Fin k × Bool)) (x : Fin k × Bool) (Q : PushoutI φ),
      List.IsChain (fun a b : Fin k × Bool => a.1 = b.1 → a.2 = b.2) (x :: L) →
      RS aa σ 1 x.2 Q →
      ∃ i ε, RS aa σ i ε (Q * gen aa σ 0 true ^ ex x *
        (L.map fun y => cond y.2 (FF aa σ y.1) (FF aa σ y.1)⁻¹).prod) := by
  intro L
  induction L with
  | nil =>
    intro x Q _ hQ
    obtain ⟨s, hs⟩ := RS_zpow ha hne hσ hQ (ex_ne_zero x)
    exact ⟨0, s, by simpa using hs⟩
  | cons y L ih =>
    intro x Q hch hQ
    rw [List.isChain_cons_cons] at hch
    obtain ⟨s, hs⟩ := RS_zpow ha hne hσ hQ (ex_add_ne_zero x y hch.1)
    have hQ' : RS aa σ 1 y.2 (Q * gen aa σ 0 true ^ (ex x + ex y) * gen aa σ 1 y.2) :=
      RS_step ha hne hσ hs (by simp)
    obtain ⟨i, ε, hi⟩ := ih y _ hch.2 hQ'
    refine ⟨i, ε, ?_⟩
    rw [List.map_cons, List.prod_cons, val_eq]
    have e : Q * gen aa σ 0 true ^ ex x *
        (gen aa σ 0 true ^ ex y * gen aa σ 1 y.2 * gen aa σ 0 true ^ ex y *
          (L.map fun y => cond y.2 (FF aa σ y.1) (FF aa σ y.1)⁻¹).prod) =
        Q * gen aa σ 0 true ^ (ex x + ex y) * gen aa σ 1 y.2 * gen aa σ 0 true ^ ex y *
          (L.map fun y => cond y.2 (FF aa σ y.1) (FF aa σ y.1)⁻¹).prod := by
      rw [zpow_add]; simp only [mul_assoc]
    rw [e]; exact hi

theorem prod_ne_one (hφ : ∀ i, Function.Injective (φ i)) (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ) {k : ℕ}
    (L : List (Fin k × Bool)) (hL : FreeGroup.IsReduced L) (hL0 : L ≠ []) :
    (L.map fun y => cond y.2 (FF aa σ y.1) (FF aa σ y.1)⁻¹).prod ≠ 1 := by
  rcases L with (_ | ⟨x, L⟩)
  · exact absurd rfl hL0
  · obtain ⟨s, hs⟩ := RS_zpow_base ha hne hσ (ex_ne_zero x)
    have hQ : RS aa σ 1 x.2 (gen aa σ 0 true ^ ex x * gen aa σ 1 x.2) :=
      RS_step ha hne hσ hs (by simp)
    obtain ⟨i, ε, hi⟩ := chain_state ha hne hσ L x _ hL hQ
    rw [List.map_cons, List.prod_cons, val_eq]
    exact RS_ne_one hφ ha hσ hi

theorem nonlaw (hφ : ∀ i, Function.Injective (φ i)) (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ) (k : ℕ)
    (w : FreeGroup (Fin k)) (hw : w ≠ 1) :
    ∃ f : Fin k → PushoutI φ,
      (∀ i, f i ∈ Subgroup.closure ({PushoutI.of 0 (aa 0), PushoutI.of 0 (aa 1), σ} :
        Set (PushoutI φ))) ∧ FreeGroup.lift f w ≠ 1 := by
  have hgen : ∀ (i : Fin 2) (ε : Bool), gen aa σ i ε ∈
      Subgroup.closure ({PushoutI.of 0 (aa 0), PushoutI.of 0 (aa 1), σ} : Set (PushoutI φ)) := by
    intro i ε
    have hs : σ ∈ Subgroup.closure
        ({PushoutI.of 0 (aa 0), PushoutI.of 0 (aa 1), σ} : Set (PushoutI φ)) :=
      Subgroup.subset_closure (by simp)
    have hi : PushoutI.of (φ := φ) 0 (aa i) ∈ Subgroup.closure
        ({PushoutI.of 0 (aa 0), PushoutI.of 0 (aa 1), σ} : Set (PushoutI φ)) := by
      apply Subgroup.subset_closure
      fin_cases i <;> simp
    have hi' : PushoutI.of (φ := φ) 0 (aa i)⁻¹ ∈ Subgroup.closure
        ({PushoutI.of 0 (aa 0), PushoutI.of 0 (aa 1), σ} : Set (PushoutI φ)) := by
      rw [map_inv]; exact Subgroup.inv_mem _ hi
    cases ε
    · simp only [gen, Bool.false_eq_true, if_false]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hs hi)
        (Subgroup.inv_mem _ hs)) hi'
    · simp only [gen, if_true]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hi hs) hi')
        (Subgroup.inv_mem _ hs)
  refine ⟨FF aa σ, fun i => ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ (hgen 0 true) _)
      (hgen 1 true)) (Subgroup.pow_mem _ (hgen 0 true) _)
  · have hw' : w.toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
    have := prod_ne_one hφ ha hne hσ w.toWord FreeGroup.isReduced_toWord hw'
    rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
    exact this

end Free2

def NFm (g : PushoutI φ) : Prop :=
  g ∈ (PushoutI.of (φ := φ) 0).range ∨
  ∃ (a a' : A 0) (τ : PushoutI φ), SB τ ∧ g = PushoutI.of 0 a * τ * PushoutI.of 0 a'

theorem NFm.mul_of0 {g : PushoutI φ} (h : NFm g) (c : A 0) : NFm (g * PushoutI.of 0 c) := by
  rcases h with (⟨α, rfl⟩ | ⟨a, a', τ, hτ, rfl⟩)
  · left; exact ⟨α * c, by simp⟩
  · right; exact ⟨a, a' * c, τ, hτ, by simp [mul_assoc]⟩

theorem NFm.mul_of1 {g : PushoutI φ} (h : NFm g) (b : A 1) : NFm (g * PushoutI.of 1 b) := by
  rcases h with (⟨α, rfl⟩ | ⟨a, a', τ, hτ, rfl⟩)
  · by_cases hb : b ∈ (φ 1).range
    · obtain ⟨h₀, rfl⟩ := hb
      left
      refine ⟨α * φ 0 h₀, ?_⟩
      rw [map_mul, PushoutI.of_apply_eq_base, PushoutI.of_apply_eq_base]
    · right
      exact ⟨α, 1, _, SB.one b hb, by simp⟩
  · by_cases hb : b ∈ (φ 1).range
    · obtain ⟨h₀, rfl⟩ := hb
      right
      refine ⟨a, a' * φ 0 h₀, τ, hτ, ?_⟩
      rw [map_mul, PushoutI.of_apply_eq_base, PushoutI.of_apply_eq_base]
      simp [mul_assoc]
    · by_cases ha' : a' ∈ (φ 0).range
      · obtain ⟨h₀, rfl⟩ := ha'
        have e0 : PushoutI.of (φ := φ) 0 (φ 0 h₀) = PushoutI.of 1 (φ 1 h₀) := by
          rw [PushoutI.of_apply_eq_base, PushoutI.of_apply_eq_base]
        cases hτ with
        | one b₀ hb₀ =>
          by_cases hc : b₀ * φ 1 h₀ * b ∈ (φ 1).range
          · obtain ⟨h₁, e₁⟩ := hc
            left
            refine ⟨a * φ 0 h₁, ?_⟩
            rw [e0, map_mul, PushoutI.of_apply_eq_base φ 0 h₁, ← PushoutI.of_apply_eq_base φ 1 h₁,
              e₁]
            simp [mul_assoc]
          · right
            refine ⟨a, 1, _, SB.one _ hc, ?_⟩
            rw [e0]; simp [mul_assoc]
        | snoc τ₀ a₁ b₁ ha₁ hb₁ hτ₀ =>
          by_cases hc : b₁ * φ 1 h₀ * b ∈ (φ 1).range
          · obtain ⟨h₁, e₁⟩ := hc
            right
            refine ⟨a, a₁ * φ 0 h₁, τ₀, hτ₀, ?_⟩
            rw [e0, map_mul, PushoutI.of_apply_eq_base φ 0 h₁, ← PushoutI.of_apply_eq_base φ 1 h₁,
              e₁]
            simp [mul_assoc]
          · right
            refine ⟨a, 1, _, SB.snoc τ₀ a₁ _ ha₁ hc hτ₀, ?_⟩
            rw [e0]; simp [mul_assoc]
      · right
        exact ⟨a, 1, _, SB.snoc τ a' b ha' hb hτ, by simp [mul_assoc]⟩

theorem NFm.all (g : PushoutI φ) : NFm g := by
  have key : ∀ g₀ : PushoutI φ, NFm g₀ → NFm (g₀ * g) := by
    induction g using PushoutI.induction_on with
    | of i x =>
      intro g₀ h₀
      match i with
      | 0 => exact h₀.mul_of0 x
      | 1 => exact h₀.mul_of1 x
    | base h =>
      intro g₀ h₀
      rw [← PushoutI.of_apply_eq_base φ 0]
      exact h₀.mul_of0 _
    | mul x y hx hy =>
      intro g₀ h₀
      rw [← mul_assoc]
      exact hy _ (hx _ h₀)
  have := key 1 (Or.inl (one_mem _))
  simpa using this

theorem exists_three_cosets (hns : ¬ Function.Surjective (φ 0))
    (hI : ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N') :
    ∃ a₁ a₂ : A 0, a₁ ∉ (φ 0).range ∧ a₂ ∉ (φ 0).range ∧ a₁⁻¹ * a₂ ∉ (φ 0).range := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A 0, a₀ ∉ (φ 0).range := by
    by_contra h
    push_neg at h
    exact hns (fun a => h a)

  let f : A 0 →* ℤˣ := MonoidHom.mk' (fun a => if a ∈ (φ 0).range then 1 else -1) (by
    intro a b
    by_cases ha : a ∈ (φ 0).range <;> by_cases hb : b ∈ (φ 0).range
    · simp [ha, hb, mul_mem ha hb]
    · have : a * b ∉ (φ 0).range := fun h => hb (by
        have := mul_mem (inv_mem ha) h
        simpa using this)
      simp [ha, hb, this]
    · have : a * b ∉ (φ 0).range := fun h => ha (by
        have := mul_mem h (inv_mem hb)
        simpa using this)
      simp [ha, hb, this]
    · have hai : a⁻¹ ∉ (φ 0).range := fun h => ha (by simpa using inv_mem h)
      have : a * b ∈ (φ 0).range := by
        have := hcon a⁻¹ b hai hb
        simpa using this
      simp [ha, hb, this])
  let fam : ∀ i : Fin 2, A i →* ℤˣ := fun i => match i with
    | 0 => f
    | 1 => 1
  have hfam : ∀ i : Fin 2, (fam i).comp (φ i) = (1 : H →* ℤˣ) := by
    intro i
    match i with
    | 0 =>
      ext h
      have : φ 0 h ∈ (φ 0).range := ⟨h, rfl⟩
      simp [fam, f, this]
    | 1 => ext h; simp [fam]
  let F : PushoutI φ →* ℤˣ := PushoutI.lift fam 1 hfam
  have hle := hI F.ker inferInstance inferInstance
  have hb : (PushoutI.base φ).range ≤ F.ker := by
    rintro _ ⟨h, rfl⟩
    simp [F, MonoidHom.mem_ker]
  have h0 : PushoutI.of (φ := φ) 0 a₀ ∈ F.ker := (sup_le hb le_rfl) (hle ⟨a₀, rfl⟩)
  have : F (PushoutI.of 0 a₀) = -1 := by
    simp only [F, PushoutI.lift_of, fam, f, MonoidHom.mk'_apply, if_neg ha₀]
  rw [MonoidHom.mem_ker, this] at h0
  exact absurd h0 (by decide)

theorem exists_N_not_mem (hφ : ∀ i, Function.Injective (φ i))
    (hns : ¬ Function.Surjective (φ 0))
    (hI : ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N')
    [hRF : Group.ResiduallyFinite (PushoutI φ)]
    (hlaw : OMA.S_kourovka_19_6b_lower_near_frattini.HasLaw H)
    (s : PushoutI φ) (hs : s ∉ (PushoutI.of (φ := φ) 0).range) :
    ∃ N : Subgroup (PushoutI φ), N.Normal ∧ N.FiniteIndex ∧ s ∉ (PushoutI.base φ).range ⊔ N := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨a₁, a₂, h₁, h₂, h₁₂⟩ := exists_three_cosets hns hI
  rcases NFm.all s with (hs' | ⟨a, a', τ, hτ, e⟩)
  · exact hs hs'
  obtain ⟨k, w, hw, hlawH⟩ := hlaw
  have ha : ∀ i : Fin 2, (![a₁, a₂] : Fin 2 → A 0) i ∉ (φ 0).range := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hne : ∀ i j : Fin 2, i ≠ j →
      ((![a₁, a₂] : Fin 2 → A 0) i)⁻¹ * (![a₁, a₂] : Fin 2 → A 0) j ∉ (φ 0).range := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h₁₂
    · intro h
      apply h₁₂
      have h' : a₂⁻¹ * a₁ ∈ (φ 0).range := h
      have := inv_mem h'
      rw [mul_inv_rev, inv_inv] at this
      exact this
    · exact absurd rfl hij
  obtain ⟨f, hf, hfw⟩ := nonlaw hφ ha hne hτ.red k w hw
  apply hfw
  apply Group.eq_one_iff_forall_finiteIndexNormalSubroup
  intro N
  rw [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff]
  have hN : N.toSubgroup.Normal := N.isNormal'
  have hNf : N.toSubgroup.FiniteIndex := N.isFiniteIndex'
  have hA := hI N.toSubgroup hN hNf
  have hsM := hcon N.toSubgroup hN hNf

  have hfM : ∀ i, f i ∈ (PushoutI.base φ).range ⊔ N.toSubgroup := by
    intro i
    refine (Subgroup.closure_le _).2 ?_ (hf i)
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with (rfl | rfl | rfl)
    · exact hA ⟨_, rfl⟩
    · exact hA ⟨_, rfl⟩
    · have e' : g = (PushoutI.of 0 a)⁻¹ * s * (PushoutI.of 0 a')⁻¹ := by
        rw [e]; simp [mul_assoc]
      rw [e']
      exact mul_mem (mul_mem (inv_mem (hA ⟨a, rfl⟩)) hsM) (inv_mem (hA ⟨a', rfl⟩))
  have hdec : ∀ i, ∃ h : H, (PushoutI.base φ h)⁻¹ * f i ∈ N.toSubgroup := by
    intro i
    have := hfM i
    rw [Subgroup.mem_sup_of_normal_right] at this
    obtain ⟨y, ⟨h, rfl⟩, z, hz, hyz⟩ := this
    exact ⟨h, by rw [← hyz]; simpa using hz⟩
  choose hh hhN using hdec

  let π := QuotientGroup.mk' N.toSubgroup
  have e1 : π.comp (FreeGroup.lift f) = FreeGroup.lift (fun i => π (f i)) := by
    ext i; simp
  have e2 : (π.comp (PushoutI.base φ)).comp (FreeGroup.lift hh) =
      FreeGroup.lift (fun i => π (PushoutI.base φ (hh i))) := by
    ext i; simp
  have e3 : (fun i => π (f i)) = fun i => π (PushoutI.base φ (hh i)) := by
    funext i
    have := hhN i
    simp only [π, QuotientGroup.mk'_apply]
    rw [eq_comm, QuotientGroup.eq]
    exact this
  have e4 : π (FreeGroup.lift f w) = 1 := by
    have h5 : π (FreeGroup.lift f w) = (π.comp (FreeGroup.lift f)) w := rfl
    rw [h5, e1, e3, ← e2]
    simp [hlawH hh]
  exact (QuotientGroup.eq_one_iff _).1 e4

theorem exists_N_forall (hφ : ∀ i, Function.Injective (φ i))
    (hns : ¬ Function.Surjective (φ 0))
    (hI : ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N')
    [hRF : Group.ResiduallyFinite (PushoutI φ)]
    (hlaw : OMA.S_kourovka_19_6b_lower_near_frattini.HasLaw H)
    (S : Finset (PushoutI φ)) (hS : ∀ s ∈ S, s ∉ (PushoutI.of (φ := φ) 0).range) :
    ∃ N : Subgroup (PushoutI φ), N.Normal ∧ N.FiniteIndex ∧
      ∀ s ∈ S, s ∉ (PushoutI.base φ).range ⊔ N := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤, inferInstance, inferInstance, by simp⟩
  | insert s S hsS ih =>
    obtain ⟨N₁, hN₁, hN₁f, h₁⟩ := ih (fun s' hs' => hS s' (Finset.mem_insert_of_mem hs'))
    obtain ⟨N₂, hN₂, hN₂f, h₂⟩ := exists_N_not_mem hφ hns hI hlaw s
      (hS s (Finset.mem_insert_self _ _))
    refine ⟨N₁ ⊓ N₂, inferInstance, inferInstance, ?_⟩
    intro s' hs'
    rcases Finset.mem_insert.1 hs' with (rfl | hs'')
    · have hle : (PushoutI.base φ).range ⊔ (N₁ ⊓ N₂) ≤ (PushoutI.base φ).range ⊔ N₂ :=
        sup_le_sup_left inf_le_right _
      exact fun h => h₂ (hle h)
    · have hle : (PushoutI.base φ).range ⊔ (N₁ ⊓ N₂) ≤ (PushoutI.base φ).range ⊔ N₁ :=
        sup_le_sup_left inf_le_left _
      exact fun h => h₁ s' hs'' (hle h)

section Choice

variable {a : A 0} {b : A 1}

theorem red_v_pow (ha : a ∉ (φ 0).range) (hb : b ∉ (φ 1).range) (n : ℕ) :
    Red (φ := φ) 1 0 ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (n + 1)) := by
  induction n with
  | zero => simpa using (Red.single (φ := φ) hb).append (by decide) (Red.single ha)
  | succ n ih =>
    rw [pow_succ]
    exact ih.append (by decide) ((Red.single (φ := φ) hb).append (by decide) (Red.single ha))

theorem red_u_pow (ha : a ∉ (φ 0).range) (hb : b ∉ (φ 1).range) (n : ℕ) :
    Red (φ := φ) 0 1 ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (n + 1)) := by
  induction n with
  | zero => simpa using (Red.single (φ := φ) ha).append (by decide) (Red.single hb)
  | succ n ih =>
    rw [pow_succ]
    exact ih.append (by decide) ((Red.single (φ := φ) ha).append (by decide) (Red.single hb))

theorem conj_red11 (ha : a ∉ (φ 0).range) (hb : b ∉ (φ 1).range) {g : PushoutI φ}
    (hg : Red 1 1 g) (n : ℕ) :
    Red 1 1 ((PushoutI.of 1 b * PushoutI.of 0 a) ^ n * g *
      ((PushoutI.of 1 b * PushoutI.of 0 a) ^ n)⁻¹) := by
  have hai : a⁻¹ ∉ (φ 0).range := fun h => ha (by simpa using inv_mem h)
  have hbi : b⁻¹ ∉ (φ 1).range := fun h => hb (by simpa using inv_mem h)
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    have := ((((Red.single (φ := φ) hb).append (by decide) (Red.single ha)).append (by decide)
      ih).append (by decide) (Red.single hai)).append (by decide) (Red.single hbi)
    rw [pow_succ']
    simpa [mul_assoc] using this

theorem conj_red00 (ha : a ∉ (φ 0).range) (hb : b ∉ (φ 1).range) {g : PushoutI φ}
    (hg : Red 0 0 g) (n : ℕ) :
    Red 0 0 ((PushoutI.of 0 a * PushoutI.of 1 b) ^ n * g *
      ((PushoutI.of 0 a * PushoutI.of 1 b) ^ n)⁻¹) := by
  have hai : a⁻¹ ∉ (φ 0).range := fun h => ha (by simpa using inv_mem h)
  have hbi : b⁻¹ ∉ (φ 1).range := fun h => hb (by simpa using inv_mem h)
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    have := ((((Red.single (φ := φ) ha).append (by decide) (Red.single hb)).append (by decide)
      ih).append (by decide) (Red.single hbi)).append (by decide) (Red.single hai)
    rw [pow_succ']
    simpa [mul_assoc] using this

theorem TA0 (hb : b ∉ (φ 1).range) (α : A 0) :
    PushoutI.of 1 b * PushoutI.of 0 a * PushoutI.of 0 α * (PushoutI.of 1 b * PushoutI.of 0 a)⁻¹ ∈
      (PushoutI.base φ).range ∨
    Red (φ := φ) 1 1 (PushoutI.of 1 b * PushoutI.of 0 a * PushoutI.of 0 α *
      (PushoutI.of 1 b * PushoutI.of 0 a)⁻¹) := by
  have hbi : b⁻¹ ∉ (φ 1).range := fun h => hb (by simpa using inv_mem h)
  have e : PushoutI.of (φ := φ) 1 b * PushoutI.of 0 a * PushoutI.of 0 α *
      (PushoutI.of 1 b * PushoutI.of 0 a)⁻¹ =
      PushoutI.of 1 b * PushoutI.of 0 (a * α * a⁻¹) * PushoutI.of 1 b⁻¹ := by
    simp [mul_assoc]
  rw [e]
  by_cases h1 : a * α * a⁻¹ ∈ (φ 0).range
  · obtain ⟨h, eh⟩ := h1
    have e2 : PushoutI.of (φ := φ) 1 b * PushoutI.of 0 (a * α * a⁻¹) * PushoutI.of 1 b⁻¹ =
        PushoutI.of 1 (b * φ 1 h * b⁻¹) := by
      rw [← eh, PushoutI.of_apply_eq_base, ← PushoutI.of_apply_eq_base φ 1]; simp
    rw [e2]
    by_cases h2 : b * φ 1 h * b⁻¹ ∈ (φ 1).range
    · obtain ⟨h', eh'⟩ := h2
      left
      exact ⟨h', by rw [← eh', PushoutI.of_apply_eq_base]⟩
    · right
      exact Red.single h2
  · right
    exact ((Red.single (φ := φ) hb).append (by decide) (Red.single h1)).append (by decide)
      (Red.single hbi)

theorem TA (ha : a ∉ (φ 0).range) (hb : b ∉ (φ 1).range) (n : ℕ) : ∀ α : A 0,
    (PushoutI.of 1 b * PushoutI.of 0 a) ^ (n + 1) * PushoutI.of 0 α *
      ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (n + 1))⁻¹ ∈ (PushoutI.base φ).range ∨
    Red (φ := φ) 1 1 ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (n + 1) * PushoutI.of 0 α *
      ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (n + 1))⁻¹) := by
  induction n with
  | zero =>
    intro α
    simpa using TA0 (a := a) hb α
  | succ n ih =>
    intro α
    have e : (PushoutI.of (φ := φ) 1 b * PushoutI.of 0 a) ^ (n + 1 + 1) * PushoutI.of 0 α *
        ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (n + 1 + 1))⁻¹ =
        (PushoutI.of 1 b * PushoutI.of 0 a) ^ (n + 1) *
          (PushoutI.of 1 b * PushoutI.of 0 a * PushoutI.of 0 α *
            (PushoutI.of 1 b * PushoutI.of 0 a)⁻¹) *
          ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (n + 1))⁻¹ := by
      rw [pow_succ _ (n + 1)]; simp only [mul_inv_rev, mul_assoc]
    rw [e]
    rcases TA0 (a := a) hb α with (⟨h, eh⟩ | hred)
    · rw [← eh, ← PushoutI.of_apply_eq_base φ 0]
      exact ih (φ 0 h)
    · right
      exact conj_red11 ha hb hred (n + 1)

theorem TB0 (ha : a ∉ (φ 0).range) (hb : b ∉ (φ 1).range) (α : A 0) :
    PushoutI.of 0 a * PushoutI.of 1 b * PushoutI.of 0 α * (PushoutI.of 0 a * PushoutI.of 1 b)⁻¹ ∈
      (PushoutI.of (φ := φ) 0).range ∨
    Red (φ := φ) 0 0 (PushoutI.of 0 a * PushoutI.of 1 b * PushoutI.of 0 α *
      (PushoutI.of 0 a * PushoutI.of 1 b)⁻¹) := by
  have hai : a⁻¹ ∉ (φ 0).range := fun h => ha (by simpa using inv_mem h)
  have hbi : b⁻¹ ∉ (φ 1).range := fun h => hb (by simpa using inv_mem h)
  have e : PushoutI.of (φ := φ) 0 a * PushoutI.of 1 b * PushoutI.of 0 α *
      (PushoutI.of 0 a * PushoutI.of 1 b)⁻¹ =
      PushoutI.of 0 a * (PushoutI.of 1 b * PushoutI.of 0 α * PushoutI.of 1 b⁻¹) *
        PushoutI.of 0 a⁻¹ := by
    simp [mul_assoc]
  rw [e]
  by_cases h1 : α ∈ (φ 0).range
  · obtain ⟨h, rfl⟩ := h1
    have e2 : PushoutI.of (φ := φ) 1 b * PushoutI.of 0 (φ 0 h) * PushoutI.of 1 b⁻¹ =
        PushoutI.of 1 (b * φ 1 h * b⁻¹) := by
      rw [PushoutI.of_apply_eq_base, ← PushoutI.of_apply_eq_base φ 1]; simp
    rw [e2]
    by_cases h2 : b * φ 1 h * b⁻¹ ∈ (φ 1).range
    · obtain ⟨h', eh'⟩ := h2
      left
      refine ⟨a * φ 0 h' * a⁻¹, ?_⟩
      rw [← eh', PushoutI.of_apply_eq_base, ← PushoutI.of_apply_eq_base φ 0]; simp
    · right
      exact ((Red.single (φ := φ) ha).append (by decide) (Red.single h2)).append (by decide)
        (Red.single hai)
  · right
    have := ((((Red.single (φ := φ) ha).append (by decide) (Red.single hb)).append (by decide)
      (Red.single h1)).append (by decide) (Red.single hbi)).append (by decide) (Red.single hai)
    simpa [mul_assoc] using this

theorem TB (ha : a ∉ (φ 0).range) (hb : b ∉ (φ 1).range) (n : ℕ) : ∀ α : A 0,
    (PushoutI.of 0 a * PushoutI.of 1 b) ^ (n + 1) * PushoutI.of 0 α *
      ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (n + 1))⁻¹ ∈ (PushoutI.of (φ := φ) 0).range ∨
    Red (φ := φ) 0 0 ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (n + 1) * PushoutI.of 0 α *
      ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (n + 1))⁻¹) := by
  induction n with
  | zero =>
    intro α
    simpa using TB0 ha hb α
  | succ n ih =>
    intro α
    have e : (PushoutI.of (φ := φ) 0 a * PushoutI.of 1 b) ^ (n + 1 + 1) * PushoutI.of 0 α *
        ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (n + 1 + 1))⁻¹ =
        (PushoutI.of 0 a * PushoutI.of 1 b) ^ (n + 1) *
          (PushoutI.of 0 a * PushoutI.of 1 b * PushoutI.of 0 α *
            (PushoutI.of 0 a * PushoutI.of 1 b)⁻¹) *
          ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (n + 1))⁻¹ := by
      rw [pow_succ _ (n + 1)]; simp only [mul_inv_rev, mul_assoc]
    rw [e]
    rcases TB0 ha hb α with (⟨α', eα'⟩ | hred)
    · rw [← eα']
      exact ih α'
    · right
      exact conj_red00 ha hb hred (n + 1)

theorem not_both (hφ : ∀ i, Function.Injective (φ i)) (ha : a ∉ (φ 0).range)
    (hb : b ∉ (φ 1).range) (y : PushoutI φ) (hy : y ∉ (PushoutI.base φ).range) (i j : ℕ)
    (h1 : ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (i + 1))⁻¹ * y *
      (PushoutI.of 1 b * PushoutI.of 0 a) ^ (i + 1) ∈ (PushoutI.of (φ := φ) 0).range)
    (h2 : ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (j + 1))⁻¹ * y *
      (PushoutI.of 0 a * PushoutI.of 1 b) ^ (j + 1) ∈ (PushoutI.of (φ := φ) 0).range) : False := by
  obtain ⟨α, e1⟩ := h1
  obtain ⟨α', e2⟩ := h2
  have ey1 : y = (PushoutI.of 1 b * PushoutI.of 0 a) ^ (i + 1) * PushoutI.of 0 α *
      ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (i + 1))⁻¹ := by
    rw [e1]; simp [mul_assoc]
  have ey2 : y = (PushoutI.of 0 a * PushoutI.of 1 b) ^ (j + 1) * PushoutI.of 0 α' *
      ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (j + 1))⁻¹ := by
    rw [e2]; simp [mul_assoc]
  rcases TA ha hb i α with (hA | hA)
  · exact hy (ey1 ▸ hA)
  · have h11 : Red 1 1 y := ey1 ▸ hA
    rcases TB ha hb j α' with (hB | hB)
    · exact h11.not_mem_of0_of_start hφ (ey2 ▸ hB)
    · have h00 : Red 0 0 y := ey2 ▸ hB
      have := (h00.inv.append (by decide) h11).ne_one hφ
      simp at this

theorem pow_diff_v (hφ : ∀ i, Function.Injective (φ i)) (ha : a ∉ (φ 0).range)
    (hb : b ∉ (φ 1).range) (i j : ℕ) (hij : i ≠ j) :
    ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (i + 1))⁻¹ *
      (PushoutI.of 1 b * PushoutI.of 0 a) ^ (j + 1) ∉ (PushoutI.of (φ := φ) 0).range := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    have e : ((PushoutI.of (φ := φ) 1 b * PushoutI.of 0 a) ^ (i + 1))⁻¹ *
        (PushoutI.of 1 b * PushoutI.of 0 a) ^ (i + d + 1 + 1) =
        (PushoutI.of 1 b * PushoutI.of 0 a) ^ (d + 1) := by
      rw [show i + d + 1 + 1 = (i + 1) + (d + 1) by omega, pow_add _ (i + 1) (d + 1)]; simp
    rw [e]
    exact (red_v_pow ha hb d).not_mem_of0_of_start hφ
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
    intro hc
    have e : (((PushoutI.of (φ := φ) 1 b * PushoutI.of 0 a) ^ (j + d + 1 + 1))⁻¹ *
        (PushoutI.of 1 b * PushoutI.of 0 a) ^ (j + 1))⁻¹ =
        (PushoutI.of 1 b * PushoutI.of 0 a) ^ (d + 1) := by
      rw [show j + d + 1 + 1 = (j + 1) + (d + 1) by omega, pow_add _ (j + 1) (d + 1)]; simp
    exact (red_v_pow ha hb d).not_mem_of0_of_start hφ (e ▸ inv_mem hc)

theorem pow_diff_u (hφ : ∀ i, Function.Injective (φ i)) (ha : a ∉ (φ 0).range)
    (hb : b ∉ (φ 1).range) (i j : ℕ) (hij : i ≠ j) :
    ((PushoutI.of 0 a * PushoutI.of 1 b) ^ (i + 1))⁻¹ *
      (PushoutI.of 0 a * PushoutI.of 1 b) ^ (j + 1) ∉ (PushoutI.of (φ := φ) 0).range := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    have e : ((PushoutI.of (φ := φ) 0 a * PushoutI.of 1 b) ^ (i + 1))⁻¹ *
        (PushoutI.of 0 a * PushoutI.of 1 b) ^ (i + d + 1 + 1) =
        (PushoutI.of 0 a * PushoutI.of 1 b) ^ (d + 1) := by
      rw [show i + d + 1 + 1 = (i + 1) + (d + 1) by omega, pow_add _ (i + 1) (d + 1)]; simp
    rw [e]
    exact (red_u_pow ha hb d).not_mem_of0_of_end hφ
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
    intro hc
    have e : (((PushoutI.of (φ := φ) 0 a * PushoutI.of 1 b) ^ (j + d + 1 + 1))⁻¹ *
        (PushoutI.of 0 a * PushoutI.of 1 b) ^ (j + 1))⁻¹ =
        (PushoutI.of 0 a * PushoutI.of 1 b) ^ (d + 1) := by
      rw [show j + d + 1 + 1 = (j + 1) + (d + 1) by omega, pow_add _ (j + 1) (d + 1)]; simp
    exact (red_u_pow ha hb d).not_mem_of0_of_end hφ (e ▸ inv_mem hc)

end Choice

theorem select_t (R : Subgroup (PushoutI φ)) (z y : PushoutI φ) (P : Finset (PushoutI φ))
    (hz1 : ∀ i : ℕ, (z ^ (i + 1))⁻¹ * y * z ^ (i + 1) ∉ R)
    (hz2 : ∀ i j : ℕ, i ≠ j → (z ^ (i + 1))⁻¹ * z ^ (j + 1) ∉ R) :
    ∃ t : PushoutI φ, t⁻¹ * y * t ∉ R ∧ ∀ p ∈ P, t⁻¹ * p ∉ R := by
  by_contra hcon
  push_neg at hcon
  have hex : ∀ i : ℕ, ∃ p ∈ P, (z ^ (i + 1))⁻¹ * p ∈ R := fun i => hcon _ (hz1 i)
  choose g hgP hgR using hex
  have hinj : Function.Injective (fun i : ℕ => (⟨g i, hgP i⟩ : {x // x ∈ P})) := by
    intro i j hij
    have hij' : g i = g j := congrArg Subtype.val hij
    by_contra hne
    apply hz2 i j hne
    have := R.mul_mem (hgR i) (R.inv_mem (hgR j))
    rw [hij'] at this
    simpa [mul_assoc] using this
  exact not_injective_infinite_finite _ hinj

theorem exists_t (hφ : ∀ i, Function.Injective (φ i)) (hns : ∀ i, ¬ Function.Surjective (φ i))
    (y : PushoutI φ) (hy : y ∉ (PushoutI.base φ).range) (P : Finset (PushoutI φ)) :
    ∃ t : PushoutI φ, t⁻¹ * y * t ∉ (PushoutI.of (φ := φ) 0).range ∧
      ∀ p ∈ P, t⁻¹ * p ∉ (PushoutI.of (φ := φ) 0).range := by
  obtain ⟨a, ha⟩ : ∃ a : A 0, a ∉ (φ 0).range := by
    by_contra h
    push_neg at h
    exact hns 0 (fun a => h a)
  obtain ⟨b, hb⟩ : ∃ b : A 1, b ∉ (φ 1).range := by
    by_contra h
    push_neg at h
    exact hns 1 (fun b => h b)
  by_cases hv : ∃ i : ℕ, ((PushoutI.of 1 b * PushoutI.of 0 a) ^ (i + 1))⁻¹ * y *
      (PushoutI.of 1 b * PushoutI.of 0 a) ^ (i + 1) ∈ (PushoutI.of (φ := φ) 0).range
  · obtain ⟨i, hi⟩ := hv
    exact select_t _ (PushoutI.of 0 a * PushoutI.of 1 b) y P
      (fun j hj => not_both hφ ha hb y hy i j hi hj) (pow_diff_u hφ ha hb)
  · push_neg at hv
    exact select_t _ (PushoutI.of 1 b * PushoutI.of 0 a) y P hv (pow_diff_v hφ ha hb)

theorem caseI_dense0 (hφ : ∀ i, Function.Injective (φ i))
    (hns : ∀ i, ¬ Function.Surjective (φ i))
    [hRF : Group.ResiduallyFinite (PushoutI φ)]
    (hlaw : OMA.S_kourovka_19_6b_lower_near_frattini.HasLaw H)
    (hI : ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ N') :
    OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) ⊆
      Set.range (PushoutI.base φ) := by
  classical
  intro x hx
  by_contra hxb
  refine caseI_of_counting hφ (hns 0) hI x ?_ hx
  intro P
  have hxi : x⁻¹ ∉ (PushoutI.base φ).range := by
    rintro ⟨h, e⟩
    exact hxb ⟨h⁻¹, by rw [map_inv, e, inv_inv]⟩
  obtain ⟨t, ht1, ht2⟩ := exists_t hφ hns x⁻¹ hxi P
  obtain ⟨N, hN, hNf, hS⟩ := exists_N_forall hφ (hns 0) hI hlaw
    (insert (t⁻¹ * x⁻¹ * t) (P.image fun p => t⁻¹ * p)) (by
      intro s hs
      rcases Finset.mem_insert.1 hs with (rfl | hs')
      · exact ht1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs'
        exact ht2 p hp)
  exact ⟨N, hN, hNf, t, hS _ (Finset.mem_insert_self _ _),
    fun p hp => hS _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))⟩

theorem lnf_transport {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) {x : G₁}
    (hx : x ∈ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini G₁) :
    e x ∈ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini G₂ := by
  intro K' hK'
  have hsurj : Function.Surjective (e : G₁ →* G₂) := e.surjective
  have h0 : (K'.comap (e : G₁ →* G₂)).index = 0 := by
    rw [Subgroup.index_comap_of_surjective K' hsurj]; exact hK'
  have h1 := hx _ h0
  have h2 : ((K'.comap (e : G₁ →* G₂)) ⊔ Subgroup.zpowers x).map (e : G₁ →* G₂) =
      K' ⊔ Subgroup.zpowers (e x) := by
    rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hsurj, MonoidHom.map_zpowers]
    rfl
  rw [← h2, Subgroup.index_map_equiv]
  exact h1

section Mirror

variable (φ)

abbrev φs : ∀ i : Fin 2, H →* A (1 - i) := fun i => φ (1 - i)

def Θ : PushoutI φ →* PushoutI (φs φ) :=
  PushoutI.lift
    (fun i => match i with
      | 0 => (PushoutI.of (φ := φs φ) 1 : A 0 →* PushoutI (φs φ))
      | 1 => (PushoutI.of (φ := φs φ) 0 : A 1 →* PushoutI (φs φ)))
    (PushoutI.base (φs φ))
    (by
      intro i
      match i with
      | 0 => exact PushoutI.of_comp_eq_base (φ := φs φ) 1
      | 1 => exact PushoutI.of_comp_eq_base (φ := φs φ) 0)

def Θ' : PushoutI (φs φ) →* PushoutI φ :=
  PushoutI.lift (fun i => PushoutI.of (φ := φ) (1 - i)) (PushoutI.base φ)
    (fun i => PushoutI.of_comp_eq_base (φ := φ) (1 - i))

theorem Θ'_Θ : (Θ' φ).comp (Θ φ) = MonoidHom.id _ := by
  apply PushoutI.hom_ext
  · intro i
    match i with
    | 0 => ext x; simp [Θ, Θ']
    | 1 => ext x; simp [Θ, Θ']
  · ext h; simp [Θ, Θ']

theorem Θ_Θ' : (Θ φ).comp (Θ' φ) = MonoidHom.id _ := by
  apply PushoutI.hom_ext
  · intro i
    match i with
    | 0 => ext x; simp [Θ, Θ']
    | 1 => ext x; simp [Θ, Θ']
  · ext h; simp [Θ, Θ']

def Θe : PushoutI φ ≃* PushoutI (φs φ) :=
  MonoidHom.toMulEquiv (Θ φ) (Θ' φ) (Θ'_Θ φ) (Θ_Θ' φ)

end Mirror

section Mirror2

theorem caseI_dense1 (hφ : ∀ i, Function.Injective (φ i))
    (hns : ∀ i, ¬ Function.Surjective (φ i))
    [hRF : Group.ResiduallyFinite (PushoutI φ)]
    (hlaw : OMA.S_kourovka_19_6b_lower_near_frattini.HasLaw H)
    (hI : ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) 1).range ≤ (PushoutI.base φ).range ⊔ N') :
    OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) ⊆
      Set.range (PushoutI.base φ) := by

  have hRF' : Group.ResiduallyFinite (PushoutI (φs φ)) := by
    rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
    intro g' hg'
    have hg : (Θe φ).symm g' ≠ 1 := by
      intro h
      apply hg'
      have := congrArg (Θe φ) h
      simpa using this
    obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hg
    have hsurj : Function.Surjective ((Θe φ).symm : PushoutI (φs φ) →* PushoutI φ) :=
      (Θe φ).symm.surjective
    have hnorm : (N.toSubgroup.comap ((Θe φ).symm : PushoutI (φs φ) →* PushoutI φ)).Normal :=
      N.isNormal'.comap _
    have hfi : (N.toSubgroup.comap ((Θe φ).symm : PushoutI (φs φ) →* PushoutI φ)).FiniteIndex := by
      constructor
      rw [Subgroup.index_comap_of_surjective _ hsurj]
      exact N.isFiniteIndex'.index_ne_zero
    refine ⟨⟨N.toSubgroup.comap ((Θe φ).symm : PushoutI (φs φ) →* PushoutI φ), hnorm, hfi⟩, ?_⟩
    intro hmem
    apply hN
    rw [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff]
    exact hmem

  have hI' : ∀ N' : Subgroup (PushoutI (φs φ)), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φs φ) 0).range ≤ (PushoutI.base (φs φ)).range ⊔ N' := by
    intro N' hN' hN'f
    rintro _ ⟨x, rfl⟩
    have hsurj : Function.Surjective (Θ φ) := (Θe φ).surjective
    have hnorm : (N'.comap (Θ φ)).Normal := hN'.comap _
    have hfi : (N'.comap (Θ φ)).FiniteIndex := by
      constructor
      rw [Subgroup.index_comap_of_surjective _ hsurj]
      exact hN'f.index_ne_zero
    have h1 := hI _ hnorm hfi ⟨x, rfl⟩
    rw [Subgroup.mem_sup_of_normal_right] at h1
    obtain ⟨y, ⟨h, rfl⟩, z, hz, hyz⟩ := h1
    have e1 : Θ φ (PushoutI.of 1 x) = PushoutI.of (φ := φs φ) 0 x := by
      simp [Θ]
    have e2 : Θ φ (PushoutI.base φ h) = PushoutI.base (φs φ) h := by
      simp [Θ]
    rw [← e1, ← hyz, map_mul, e2]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨h, rfl⟩) (Subgroup.mem_sup_right hz)
  have main := caseI_dense0 (φ := φs φ) (fun i => hφ (1 - i))
    (fun i => by
      match i with
      | 0 => exact hns 1
      | 1 => exact hns 0) hlaw hI'
  intro x hx
  have hx' := lnf_transport (Θe φ) hx
  obtain ⟨h, hh⟩ := main hx'
  refine ⟨h, ?_⟩
  have e3 : (Θe φ).symm (PushoutI.base (φs φ) h) = PushoutI.base φ h := by
    show Θ' φ (PushoutI.base (φs φ) h) = PushoutI.base φ h
    simp [Θ']
  rw [← e3, hh]
  simp

theorem main_of_dense (hφ : ∀ i, Function.Injective (φ i))
    (hns : ∀ i, ¬ Function.Surjective (φ i))
    [hRF : Group.ResiduallyFinite (PushoutI φ)]
    (hlaw : OMA.S_kourovka_19_6b_lower_near_frattini.HasLaw H)
    (hd : ∃ i : Fin 2, ∀ N' : Subgroup (PushoutI φ), N'.Normal → N'.FiniteIndex →
      (PushoutI.of (φ := φ) i).range ≤ (PushoutI.base φ).range ⊔ N') :
    OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) ⊆
      Set.range (PushoutI.base φ) := by
  obtain ⟨i, hi⟩ := hd
  match i with
  | 0 => exact caseI_dense0 hφ hns hlaw hi
  | 1 => exact caseI_dense1 hφ hns hlaw hi

end Mirror2

section Transversal

variable {K₀ F₀ : Type} [Group K₀] [Group F₀] (ψ : K₀ →* F₀)

abbrev RC := Quotient (QuotientGroup.rightRel ψ.range)

def cls (u : F₀) : RC ψ := Quotient.mk _ u

noncomputable def sec (c : RC ψ) : F₀ := Quotient.out c

theorem cls_sec (c : RC ψ) : cls ψ (sec ψ c) = c := Quotient.out_eq c

theorem cls_eq_iff {u v : F₀} : cls ψ u = cls ψ v ↔ v * u⁻¹ ∈ ψ.range := by
  unfold cls
  rw [Quotient.eq]
  exact QuotientGroup.rightRel_apply

theorem cls_mul (k : K₀) (u : F₀) : cls ψ (ψ k * u) = cls ψ u := by
  rw [cls_eq_iff]
  exact ⟨k⁻¹, by simp⟩

theorem exists_kp (u : F₀) : ∃ k : K₀, u = ψ k * sec ψ (cls ψ u) := by
  have h := cls_sec ψ (cls ψ u)
  rw [cls_eq_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [hk]; simp⟩

noncomputable def kp (u : F₀) : K₀ := Classical.choose (exists_kp ψ u)

theorem kp_spec (u : F₀) : u = ψ (kp ψ u) * sec ψ (cls ψ u) :=
  Classical.choose_spec (exists_kp ψ u)

theorem kp_mul (hψ : Function.Injective ψ) (k : K₀) (u : F₀) :
    kp ψ (ψ k * u) = k * kp ψ u := by
  have h1 := kp_spec ψ (ψ k * u)
  rw [cls_mul] at h1
  have h2 := kp_spec ψ u
  apply hψ
  have : ψ (kp ψ (ψ k * u)) * sec ψ (cls ψ u) = ψ (k * kp ψ u) * sec ψ (cls ψ u) := by
    rw [← h1, map_mul, mul_assoc, ← h2]
  exact mul_right_cancel this

theorem kp_sec (hψ : Function.Injective ψ) (c : RC ψ) : kp ψ (sec ψ c) = 1 := by
  have h := kp_spec ψ (sec ψ c)
  rw [cls_sec] at h
  apply hψ
  rw [map_one]
  have : ψ (kp ψ (sec ψ c)) * sec ψ c = 1 * sec ψ c := by rw [← h, one_mul]
  exact mul_right_cancel this

theorem cls_ne_of_not_mem {x u : F₀} (hx : x ∉ ψ.range) : cls ψ (x * u) ≠ cls ψ u := by
  intro h
  rw [cls_eq_iff] at h
  apply hx
  have := ψ.range.inv_mem h
  simpa using this

end Transversal

section Twist

variable {X : Type} (fA : A 0 →* Equiv.Perm X) (fB : A 1 →* Equiv.Perm X)
  (hcomp : ∀ h : H, fA (φ 0 h) = fB (φ 1 h)) (κ : X → ℤ)
  (hκ : ∀ (h : H) (x : X), κ (fA (φ 0 h) x) = κ x)

def rho0 : PushoutI φ →* Equiv.Perm X :=
  PushoutI.lift (fun i => match i with
      | 0 => fA
      | 1 => fB) (fA.comp (φ 0)) (by
    intro i
    match i with
    | 0 => rfl
    | 1 => ext h : 1; exact (hcomp h).symm)

def theta : Equiv.Perm (X × ℤ) where
  toFun p := (p.1, p.2 + κ p.1)
  invFun p := (p.1, p.2 - κ p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def Pr {G₀ : Type} [Group G₀] (f : G₀ →* Equiv.Perm X) : G₀ →* Equiv.Perm (X × ℤ) :=
  MonoidHom.mk' (fun g => (f g).prodCongr (Equiv.refl ℤ)) (by
    intro a b
    ext x <;> simp)

def tA : A 0 →* Equiv.Perm (X × ℤ) := (MulAut.conj (theta κ)).toMonoidHom.comp (Pr fA)

theorem tA_apply (a : A 0) (p : X × ℤ) :
    tA fA κ a p = (fA a p.1, p.2 - κ p.1 + κ (fA a p.1)) := by
  simp [tA, theta, Pr, MulAut.conj_apply]

def rhoT : PushoutI φ →* Equiv.Perm (X × ℤ) :=
  PushoutI.lift (fun i => match i with
      | 0 => tA fA κ
      | 1 => Pr fB) ((tA fA κ).comp (φ 0)) (by
    intro i
    match i with
    | 0 => rfl
    | 1 =>
      ext h p
      · simp [tA_apply, Pr, hcomp h]
      · simp [tA_apply, Pr, hκ h])

theorem rhoT_of0 (a : A 0) (p : X × ℤ) :
    rhoT fA fB hcomp κ hκ (PushoutI.of 0 a) p = (fA a p.1, p.2 - κ p.1 + κ (fA a p.1)) := by
  simp [rhoT, tA_apply]

theorem rhoT_of1 (b : A 1) (p : X × ℤ) :
    rhoT fA fB hcomp κ hκ (PushoutI.of 1 b) p = (fB b p.1, p.2) := by
  simp [rhoT, Pr]
  rfl

theorem rho0_of0 (a : A 0) (x : X) : rho0 fA fB hcomp (PushoutI.of 0 a) x = fA a x := by
  simp [rho0]

theorem rho0_of1 (b : A 1) (x : X) : rho0 fA fB hcomp (PushoutI.of 1 b) x = fB b x := by
  simp [rho0]

theorem rhoT_fst (g : PushoutI φ) : ∀ p : X × ℤ,
    (rhoT fA fB hcomp κ hκ g p).1 = rho0 fA fB hcomp g p.1 := by
  induction g using PushoutI.induction_on with
  | of i x =>
    intro p
    match i with
    | 0 => rw [rhoT_of0, rho0_of0]
    | 1 => rw [rhoT_of1, rho0_of1]
  | base h =>
    intro p
    rw [← PushoutI.of_apply_eq_base φ 0, rhoT_of0, rho0_of0]
  | mul x y hx hy =>
    intro p
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hy]

theorem rhoT_shift (g : PushoutI φ) : ∀ (x : X) (t s : ℤ),
    rhoT fA fB hcomp κ hκ g (x, t + s) =
      ((rhoT fA fB hcomp κ hκ g (x, t)).1, (rhoT fA fB hcomp κ hκ g (x, t)).2 + s) := by
  induction g using PushoutI.induction_on with
  | of i y =>
    intro x t s
    match i with
    | 0 => rw [rhoT_of0, rhoT_of0]; ext <;> simp; ring
    | 1 => rw [rhoT_of1, rhoT_of1]
  | base h =>
    intro x t s
    rw [← PushoutI.of_apply_eq_base φ 0, rhoT_of0, rhoT_of0]; ext <;> simp; ring
  | mul y z hy hz =>
    intro x t s
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hz x t s, hy]

theorem not_lnf_of_twist [Finite X] (q : PushoutI φ) (x₀ : X)
    (hq : rhoT fA fB hcomp κ hκ q (x₀, 0) = (x₀, -1)) :
    q ∉ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) := by
  classical
  set R := rhoT fA fB hcomp κ hκ with hR
  have hpow : ∀ n : ℕ, R (q ^ n) (x₀, 0) = (x₀, -(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, Equiv.Perm.mul_apply, hq]
      have := rhoT_shift fA fB hcomp κ hκ (q ^ n) x₀ 0 (-1)
      rw [zero_add] at this
      rw [← hR] at this
      rw [this, ih]
      ext <;> simp; ring
  let K : Subgroup (PushoutI φ) :=
    (MulAction.stabilizer (Equiv.Perm (X × ℤ)) ((x₀, 0) : X × ℤ)).comap R
  have hK : ∀ g, g ∈ K ↔ R g (x₀, 0) = (x₀, 0) := by
    intro g
    simp [K, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
  have hK0 : K.index = 0 := by
    by_contra h
    obtain ⟨n, hn, -, hmem⟩ := K.exists_pow_mem_of_index_ne_zero h q
    rw [hK, hpow] at hmem
    have : (-(n : ℤ)) = 0 := congrArg Prod.snd hmem
    omega
  intro hx
  have hJ0 := hx K hK0

  let S : Subgroup (PushoutI φ) :=
    (MulAction.stabilizer (Equiv.Perm X) x₀).comap (rho0 fA fB hcomp)
  have hS : ∀ g, g ∈ S ↔ rho0 fA fB hcomp g x₀ = x₀ := by
    intro g
    simp [S, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
  have hSfin : S.FiniteIndex := by
    have hk : (rho0 fA fB hcomp).ker ≤ S := by
      intro g hg
      rw [hS, MonoidHom.mem_ker.1 hg]; rfl
    exact Subgroup.finiteIndex_of_le hk
  have hSJ : S ≤ K ⊔ Subgroup.zpowers q := by
    intro g hg
    rw [hS] at hg
    have h1 : (R g (x₀, 0)).1 = x₀ := by
      rw [hR, rhoT_fst]; exact hg
    obtain ⟨n, hn⟩ : ∃ n : ℤ, R g (x₀, 0) = (x₀, n) := ⟨(R g (x₀, 0)).2, by ext <;> simp [h1]⟩

    have hz : ∀ z : ℤ, R (q ^ z) (x₀, 0) = (x₀, -z) := by
      intro z
      rcases z with (k | k)
      · simpa using hpow k
      · have h2 := hpow (k + 1)
        rw [zpow_negSucc, map_inv, Equiv.Perm.inv_eq_iff_eq]
        have := rhoT_shift fA fB hcomp κ hκ (q ^ (k + 1)) x₀ 0 (-(Int.negSucc k))
        rw [zero_add, ← hR, h2] at this
        rw [this]
        ext <;> simp [Int.negSucc_eq]
    have h3 : g * q ^ n ∈ K := by
      rw [hK, map_mul, Equiv.Perm.mul_apply, hz]
      have := rhoT_shift fA fB hcomp κ hκ g x₀ 0 (-n)
      rw [zero_add, ← hR, hn] at this
      rw [this]
      ext <;> simp
    have h4 : g = (g * q ^ n) * (q ^ n)⁻¹ := by simp
    rw [h4]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h3)
      (Subgroup.inv_mem _ (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers q n)))
  have : (K ⊔ Subgroup.zpowers q).FiniteIndex := Subgroup.finiteIndex_of_le hSJ
  exact this.index_ne_zero hJ0

end Twist

section Glue

variable {I I' : Type} (hφ : ∀ i, Function.Injective (φ i))
  (β : I × RC (φ 0) ≃ I' × RC (φ 1)) (γ : I × RC (φ 0) → H)

noncomputable def eBf (x : I × A 0) : I' × A 1 :=
  ((β (x.1, cls (φ 0) x.2)).1,
    φ 1 (kp (φ 0) x.2 * γ (x.1, cls (φ 0) x.2)) * sec (φ 1) (β (x.1, cls (φ 0) x.2)).2)

noncomputable def eBg (y : I' × A 1) : I × A 0 :=
  ((β.symm (y.1, cls (φ 1) y.2)).1,
    φ 0 (kp (φ 1) y.2 * (γ (β.symm (y.1, cls (φ 1) y.2)))⁻¹) *
      sec (φ 0) (β.symm (y.1, cls (φ 1) y.2)).2)

theorem eB_left (hφ : ∀ i, Function.Injective (φ i))
    (β : I × RC (φ 0) ≃ I' × RC (φ 1)) (γ : I × RC (φ 0) → H)
    (x : I × A 0) : eBg β γ (eBf β γ x) = x := by
  obtain ⟨i, u⟩ := x
  have h1 : cls (φ 1) (φ 1 (kp (φ 0) u * γ (i, cls (φ 0) u)) *
      sec (φ 1) (β (i, cls (φ 0) u)).2) = (β (i, cls (φ 0) u)).2 := by
    rw [cls_mul, cls_sec]
  have h2 : kp (φ 1) (φ 1 (kp (φ 0) u * γ (i, cls (φ 0) u)) *
      sec (φ 1) (β (i, cls (φ 0) u)).2) = kp (φ 0) u * γ (i, cls (φ 0) u) := by
    rw [kp_mul _ (hφ 1), kp_sec _ (hφ 1), mul_one]
  simp only [eBg, eBf, h1, h2, Prod.mk.eta, Equiv.symm_apply_apply, mul_inv_cancel_right]
  rw [← kp_spec]

theorem eB_right (hφ : ∀ i, Function.Injective (φ i))
    (β : I × RC (φ 0) ≃ I' × RC (φ 1)) (γ : I × RC (φ 0) → H)
    (y : I' × A 1) : eBf β γ (eBg β γ y) = y := by
  obtain ⟨i', v⟩ := y
  have h1 : cls (φ 0) (φ 0 (kp (φ 1) v * (γ (β.symm (i', cls (φ 1) v)))⁻¹) *
      sec (φ 0) (β.symm (i', cls (φ 1) v)).2) = (β.symm (i', cls (φ 1) v)).2 := by
    rw [cls_mul, cls_sec]
  have h2 : kp (φ 0) (φ 0 (kp (φ 1) v * (γ (β.symm (i', cls (φ 1) v)))⁻¹) *
      sec (φ 0) (β.symm (i', cls (φ 1) v)).2) = kp (φ 1) v * (γ (β.symm (i', cls (φ 1) v)))⁻¹ := by
    rw [kp_mul _ (hφ 0), kp_sec _ (hφ 0), mul_one]
  simp only [eBg, eBf, h1, h2, Prod.mk.eta, Equiv.apply_symm_apply, inv_mul_cancel_right]
  rw [← kp_spec]

noncomputable def eB : I × A 0 ≃ I' × A 1 where
  toFun := eBf β γ
  invFun := eBg β γ
  left_inv := eB_left hφ β γ
  right_inv := eB_right hφ β γ

def rL (J : Type) (i : Fin 2) : A i →* Equiv.Perm (J × A i) :=
  MonoidHom.mk' (fun a => (Equiv.refl J).prodCongr (Equiv.mulLeft a)) (by
    intro a b
    ext x <;> simp [mul_assoc])

theorem rL_apply (J : Type) (i : Fin 2) (a : A i) (x : J × A i) :
    rL J i a x = (x.1, a * x.2) := rfl

noncomputable def rB : A 1 →* Equiv.Perm (I × A 0) :=
  (eB hφ β γ).symm.permCongrHom.toMonoidHom.comp (rL I' 1)

theorem rB_apply (b : A 1) (x : I × A 0) :
    rB hφ β γ b x = eBg β γ ((eBf β γ x).1, b * (eBf β γ x).2) := rfl

theorem rcomp (h : H) : rL I 0 (φ 0 h) = rB hφ β γ (φ 1 h) := by
  ext x : 1
  rw [rB_apply, rL_apply]
  have e : ((eBf β γ x).1, φ 1 h * (eBf β γ x).2) = eBf β γ (x.1, φ 0 h * x.2) := by
    simp only [eBf, cls_mul, kp_mul _ (hφ 0), map_mul, mul_assoc]
  rw [e, eB_left hφ]

end Glue

section Walk

variable (φ)

def Pw (a : ℕ → A 0) (b : ℕ → A 1) : ℕ → PushoutI φ
  | 0 => 1
  | t + 1 => PushoutI.of 1 (b t) * PushoutI.of 0 (a t) * Pw a b t

noncomputable def ksq (a : ℕ → A 0) (b : ℕ → A 1) : ℕ → H
  | 0 => 1
  | t + 1 => kp (φ 1) (b t * (φ 1 (kp (φ 0) (a t * (φ 0 (ksq a b t) * sec (φ 0) (cls (φ 0) 1)))) *
      sec (φ 1) (cls (φ 1) 1)))

noncomputable abbrev usq (a : ℕ → A 0) (b : ℕ → A 1) (t : ℕ) : A 0 :=
  φ 0 (ksq φ a b t) * sec (φ 0) (cls (φ 0) 1)

noncomputable abbrev vsq (a : ℕ → A 0) (b : ℕ → A 1) (t : ℕ) : A 0 := a t * usq φ a b t

noncomputable abbrev gsq (a : ℕ → A 0) (b : ℕ → A 1) (t : ℕ) : A 1 :=
  φ 1 (kp (φ 0) (vsq φ a b t)) * sec (φ 1) (cls (φ 1) 1)

noncomputable abbrev gsq' (a : ℕ → A 0) (b : ℕ → A 1) (t : ℕ) : A 1 := b t * gsq φ a b t

theorem ksq_succ (a : ℕ → A 0) (b : ℕ → A 1) (t : ℕ) :
    ksq φ a b (t + 1) = kp (φ 1) (gsq' φ a b t) := rfl

end Walk

theorem stallings (hφ : ∀ i, Function.Injective (φ i)) [hfin : ∀ i, Finite (A i)] (m : ℕ)
    (hm : 0 < m) (a : ℕ → A 0) (b : ℕ → A 1) (ha : ∀ t < m, a t ∉ (φ 0).range)
    (hb : ∀ t < m, b t ∉ (φ 1).range) :
    Pw φ a b m ∉ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Fintype (RC (φ 0)) := Fintype.ofFinite _
  haveI : Fintype (RC (φ 1)) := Fintype.ofFinite _
  set c0 : RC (φ 0) := cls (φ 0) 1 with hc0
  set d0 : RC (φ 1) := cls (φ 1) 1 with hd0
  have hcu : ∀ t, cls (φ 0) (usq φ a b t) = c0 := by
    intro t; rw [usq, cls_mul, cls_sec]
  have hcv : ∀ t < m, cls (φ 0) (vsq φ a b t) ≠ c0 := by
    intro t ht
    rw [← hcu t]
    exact cls_ne_of_not_mem _ (ha t ht)
  have hdg : ∀ t, cls (φ 1) (gsq φ a b t) = d0 := by
    intro t; rw [gsq, cls_mul, cls_sec]
  have hdg' : ∀ t < m, cls (φ 1) (gsq' φ a b t) ≠ d0 := by
    intro t ht
    rw [← hdg t]
    exact cls_ne_of_not_mem _ (hb t ht)

  let f : (ZMod m × RC (φ 1)) × RC (φ 0) → (ZMod m × RC (φ 0)) × RC (φ 1) := fun x =>
    if x.2 = c0 then ((x.1.1 - 1, c0), cls (φ 1) (gsq' φ a b (x.1.1 - 1).val))
    else ((x.1.1, c0), d0)
  let s : Finset ((ZMod m × RC (φ 1)) × RC (φ 0)) :=
    (Finset.univ.image fun l : ZMod m => ((l, d0), cls (φ 0) (vsq φ a b l.val))) ∪
    (Finset.univ.image fun l : ZMod m => ((l, d0), c0))
  have hfD : ∀ l : ZMod m, f ((l, d0), cls (φ 0) (vsq φ a b l.val)) = ((l, c0), d0) := by
    intro l
    simp only [f, if_neg (hcv l.val (ZMod.val_lt l))]
  have hfE : ∀ l : ZMod m, f ((l, d0), c0) =
      ((l - 1, c0), cls (φ 1) (gsq' φ a b (l - 1).val)) := by
    intro l
    simp only [f, if_true]
  have hinj : Set.InjOn f (s : Set ((ZMod m × RC (φ 1)) × RC (φ 0))) := by
    intro x hx y hy hxy
    simp only [s, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hx hy
    rcases hx with (⟨l, rfl⟩ | ⟨l, rfl⟩) <;> rcases hy with (⟨l', rfl⟩ | ⟨l', rfl⟩)
    · rw [hfD, hfD] at hxy
      have : l = l' := by simpa using congrArg (fun z => z.1.1) hxy
      subst this; rfl
    · rw [hfD, hfE] at hxy
      have : d0 = cls (φ 1) (gsq' φ a b (l' - 1).val) := congrArg Prod.snd hxy
      exact absurd this.symm (hdg' _ (ZMod.val_lt (l' - 1)))
    · rw [hfE, hfD] at hxy
      have : cls (φ 1) (gsq' φ a b (l - 1).val) = d0 := congrArg Prod.snd hxy
      exact absurd this (hdg' _ (ZMod.val_lt (l - 1)))
    · rw [hfE, hfE] at hxy
      have : l - 1 = l' - 1 := by simpa using congrArg (fun z => z.1.1) hxy
      have : l = l' := sub_left_injective this
      subst this; rfl
  have hcard : Fintype.card ((ZMod m × RC (φ 1)) × RC (φ 0)) =
      (Finset.univ : Finset ((ZMod m × RC (φ 0)) × RC (φ 1))).card := by
    simp only [Finset.card_univ, Fintype.card_prod]
    ring
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq hcard
    (s := s) (f := f) (by intro x _; exact Finset.mem_univ x) hinj
  let β : (ZMod m × RC (φ 1)) × RC (φ 0) ≃ (ZMod m × RC (φ 0)) × RC (φ 1) :=
    g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have hβ : ∀ x ∈ s, β x = f x := fun x hx => hg x hx
  have hval : ∀ t < m, (Nat.cast t : ZMod m).val = t := by
    intro t ht
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  have hβD : ∀ t < m, β (((Nat.cast t : ZMod m), d0), cls (φ 0) (vsq φ a b t)) =
      (((Nat.cast t : ZMod m), c0), d0) := by
    intro t ht
    have h1 := hfD (Nat.cast t : ZMod m)
    rw [hval t ht] at h1
    rw [hβ, h1]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    left
    exact ⟨(Nat.cast t : ZMod m), by rw [hval t ht]⟩
  have hβE : ∀ t < m, β (((Nat.cast (t + 1) : ZMod m), d0), c0) =
      (((Nat.cast t : ZMod m), c0), cls (φ 1) (gsq' φ a b t)) := by
    intro t ht
    have h1 := hfE (Nat.cast (t + 1) : ZMod m)
    have h2 : (Nat.cast (t + 1) : ZMod m) - 1 = (Nat.cast t : ZMod m) := by
      push_cast; ring
    rw [h2, hval t ht] at h1
    rw [hβ, h1]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    right
    exact ⟨_, rfl⟩

  let γ : (ZMod m × RC (φ 1)) × RC (φ 0) → H := fun x =>
    if x.2 = c0 ∧ x.1.1 = 0 then ksq φ a b m else 1
  let ι : ℕ → ZMod m × RC (φ 1) := fun t => ((Nat.cast t : ZMod m), d0)

  have hBstep : ∀ t < m, rB hφ β γ (b t) (ι t, vsq φ a b t) =
      (ι (t + 1), φ 0 (ksq φ a b (t + 1) * (γ (ι (t + 1), c0))⁻¹) * sec (φ 0) c0) := by
    intro t ht
    rw [rB_apply]
    have hγ1 : γ (ι t, cls (φ 0) (vsq φ a b t)) = 1 := by
      simp only [γ]
      rw [if_neg]
      rintro ⟨h, -⟩
      exact hcv t ht h
    have e1 : eBf β γ (ι t, vsq φ a b t) = (((Nat.cast t : ZMod m), c0), gsq φ a b t) := by
      simp only [eBf]
      rw [hβD t ht, hγ1, mul_one]
    rw [e1]
    have e2 : eBg β γ (((Nat.cast t : ZMod m), c0), b t * gsq φ a b t) =
        (ι (t + 1), φ 0 (ksq φ a b (t + 1) * (γ (ι (t + 1), c0))⁻¹) * sec (φ 0) c0) := by
      have h3 : β.symm (((Nat.cast t : ZMod m), c0), cls (φ 1) (b t * gsq φ a b t)) =
          (ι (t + 1), c0) := by
        rw [Equiv.symm_apply_eq]
        exact (hβE t ht).symm
      simp only [eBg]
      rw [h3]
      rfl
    exact e2

  let S : ℕ → (ZMod m × RC (φ 1)) × A 0 := fun t =>
    (ι t, if t < m then usq φ a b t else sec (φ 0) c0)
  have hcast0 : ∀ t, 0 < t → t < m → (Nat.cast t : ZMod m) ≠ 0 := by
    intro t h0 ht h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact Nat.not_dvd_of_pos_of_lt h0 ht h
  have hstep : ∀ t < m, rB hφ β γ (b t) (rL (ZMod m × RC (φ 1)) 0 (a t) (S t)) = S (t + 1) := by
    intro t ht
    have e1 : rL (ZMod m × RC (φ 1)) 0 (a t) (S t) = (ι t, vsq φ a b t) := by
      simp only [S, rL_apply, if_pos ht]
    rw [e1, hBstep t ht]
    by_cases h1 : t + 1 < m
    · have hγ : γ (ι (t + 1), c0) = 1 := by
        simp only [γ, ι]
        rw [if_neg]
        rintro ⟨-, h⟩
        exact hcast0 (t + 1) (Nat.succ_pos t) h1 h
      simp only [S, if_pos h1, hγ, inv_one, mul_one]
      rfl
    · have h2 : t + 1 = m := by omega
      have hγ : γ (ι (t + 1), c0) = ksq φ a b m := by
        simp only [γ, ι]
        rw [if_pos]
        refine ⟨trivial, ?_⟩
        rw [h2]; simp
      rw [hγ, h2, mul_inv_cancel, map_one, one_mul]
      simp only [S, lt_irrefl, if_false]

  let κ : (ZMod m × RC (φ 1)) × A 0 → ℤ := fun x =>
    if x.1 = ι 0 ∧ cls (φ 0) x.2 = c0 then 1 else 0
  have hκ : ∀ (h : H) (x : (ZMod m × RC (φ 1)) × A 0),
      κ (rL (ZMod m × RC (φ 1)) 0 (φ 0 h) x) = κ x := by
    intro h x
    simp only [κ, rL_apply, cls_mul]
  have hκS0 : κ (S 0) = 1 := by
    simp only [κ, S, if_pos hm]
    rw [if_pos ⟨trivial, hcu 0⟩]
  have hκS : ∀ t, 0 < t → t < m → κ (S t) = 0 := by
    intro t h0 ht
    simp only [κ, S]
    rw [if_neg]
    rintro ⟨h, -⟩
    have : (Nat.cast t : ZMod m) = (Nat.cast 0 : ZMod m) := congrArg Prod.fst h
    rw [Nat.cast_zero] at this
    exact hcast0 t h0 ht this
  have hκv : ∀ t < m, κ (rL (ZMod m × RC (φ 1)) 0 (a t) (S t)) = 0 := by
    intro t ht
    simp only [κ, S, rL_apply, if_pos ht]
    rw [if_neg]
    rintro ⟨-, h⟩
    exact hcv t ht h
  have hpair : ∀ (t : ℕ) (x : (ZMod m × RC (φ 1)) × A 0) (z : ℤ),
      rhoT (rL (ZMod m × RC (φ 1)) 0) (rB hφ β γ) (rcomp hφ β γ) κ hκ
        (PushoutI.of 1 (b t) * PushoutI.of 0 (a t)) (x, z) =
      (rB hφ β γ (b t) (rL (ZMod m × RC (φ 1)) 0 (a t) x),
        z - κ x + κ (rL (ZMod m × RC (φ 1)) 0 (a t) x)) := by
    intro t x z
    rw [map_mul, Equiv.Perm.mul_apply, rhoT_of0, rhoT_of1]
  have hwalk : ∀ t, t + 1 ≤ m →
      rhoT (rL (ZMod m × RC (φ 1)) 0) (rB hφ β γ) (rcomp hφ β γ) κ hκ (Pw φ a b (t + 1)) (S 0, 0) =
        (S (t + 1), -1) := by
    intro t
    induction t with
    | zero =>
      intro h
      have ht : 0 < m := by omega
      have e : Pw φ a b (0 + 1) = PushoutI.of 1 (b 0) * PushoutI.of 0 (a 0) := by
        simp [Pw]
      rw [e, hpair, hstep 0 ht, hκS0, hκv 0 ht]
      rfl
    | succ t ih =>
      intro h
      have ht : t + 1 < m := by omega
      have e : Pw φ a b (t + 1 + 1) =
          PushoutI.of 1 (b (t + 1)) * PushoutI.of 0 (a (t + 1)) * Pw φ a b (t + 1) := rfl
      rw [e, map_mul, Equiv.Perm.mul_apply, ih (by omega), hpair, hstep (t + 1) ht,
        hκS (t + 1) (Nat.succ_pos t) ht, hκv (t + 1) ht]
      rfl
  have hfinal : rhoT (rL (ZMod m × RC (φ 1)) 0) (rB hφ β γ) (rcomp hφ β γ) κ hκ (Pw φ a b m)
      (S 0, 0) = (S 0, -1) := by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [hwalk t le_rfl]
    have : S (t + 1) = S 0 := by
      simp only [S, ι, lt_irrefl, if_false, if_pos hm]
      have h1 : (Nat.cast (t + 1) : ZMod (t + 1)) = (Nat.cast 0 : ZMod (t + 1)) := by simp
      rw [h1]
      simp [usq, ksq]
      rfl
    rw [this]
  exact not_lnf_of_twist _ _ _ κ hκ (Pw φ a b m) (S 0) hfinal

section LNF

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]

theorem lnf_map_surj (f : G₁ →* G₂) (hf : Function.Surjective f) {x : G₁}
    (hx : x ∈ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini G₁) :
    f x ∈ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini G₂ := by
  intro K' hK'
  have h0 : (K'.comap f).index = 0 := by
    rw [Subgroup.index_comap_of_surjective K' hf]; exact hK'
  have h1 := hx _ h0
  have h2 : ((K'.comap f) ⊔ Subgroup.zpowers x).map f = K' ⊔ Subgroup.zpowers (f x) := by
    rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hf, MonoidHom.map_zpowers]
  have h3 : f.ker ≤ (K'.comap f) ⊔ Subgroup.zpowers x :=
    le_trans (fun g hg => by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hg]; exact K'.one_mem) le_sup_left
  rw [← h2, Subgroup.index_map, sup_eq_left.2 h3, h1, zero_mul]

def lnfSub (G₀ : Type) [Group G₀] : Subgroup G₀ where
  carrier := OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini G₀
  one_mem' := by
    intro K hK
    simpa using hK
  mul_mem' := by
    intro x y hx hy K hK
    have h1 := hy _ (hx K hK)
    have hle : K ⊔ Subgroup.zpowers (x * y) ≤ K ⊔ Subgroup.zpowers x ⊔ Subgroup.zpowers y := by
      refine sup_le (le_sup_of_le_left le_sup_left) ?_
      rw [Subgroup.zpowers_le]
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)))
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers y))
    have := Subgroup.index_dvd_of_le hle
    rw [h1] at this
    exact zero_dvd_iff.1 this
  inv_mem' := by
    intro x hx K hK
    rw [Subgroup.zpowers_inv]
    exact hx K hK

instance lnfSub_normal (G₀ : Type) [Group G₀] : (lnfSub G₀).Normal := by
  constructor
  intro x hx g
  have := lnf_map_surj (MulAut.conj g : G₀ ≃* G₀).toMonoidHom (MulAut.conj g).surjective hx
  show g * x * g⁻¹ ∈ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini G₀
  simpa [MulAut.conj_apply] using this

theorem normalClosure_le_lnf {G₀ : Type} [Group G₀] {x : G₀}
    (hx : x ∈ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini G₀) :
    Subgroup.normalClosure {x} ≤ lnfSub G₀ :=
  Subgroup.normalClosure_le_normal (by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hx)

end LNF

inductive LBA : PushoutI φ → Prop
  | one (b : A 1) (a : A 0) (hb : b ∉ (φ 1).range) (ha : a ∉ (φ 0).range) :
      LBA (PushoutI.of 1 b * PushoutI.of 0 a)
  | cons (b : A 1) (a : A 0) (hb : b ∉ (φ 1).range) (ha : a ∉ (φ 0).range) (P : PushoutI φ) :
      LBA P → LBA (PushoutI.of 1 b * PushoutI.of 0 a * P)

theorem Pw_congr (a a' : ℕ → A 0) (b b' : ℕ → A 1) (m : ℕ) (h : ∀ t < m, a t = a' t ∧ b t = b' t) :
    Pw φ a b m = Pw φ a' b' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Pw]
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), (h m (Nat.lt_succ_self m)).1,
      (h m (Nat.lt_succ_self m)).2]

theorem LBA.toSeq {y : PushoutI φ} (h : LBA y) :
    ∃ (m : ℕ) (a : ℕ → A 0) (b : ℕ → A 1), 0 < m ∧ (∀ t < m, a t ∉ (φ 0).range) ∧
      (∀ t < m, b t ∉ (φ 1).range) ∧ y = Pw φ a b m := by
  classical
  induction h with
  | one b a hb ha =>
    exact ⟨1, fun _ => a, fun _ => b, Nat.one_pos, fun _ _ => ha, fun _ _ => hb, by simp [Pw]⟩
  | cons b a hb ha P _ ih =>
    obtain ⟨m, as, bs, hm, has, hbs, rfl⟩ := ih
    refine ⟨m + 1, Function.update as m a, Function.update bs m b, Nat.succ_pos m, ?_, ?_, ?_⟩
    · intro t ht
      by_cases h : t = m
      · subst h; simpa using ha
      · rw [Function.update_of_ne h]; exact has t (by omega)
    · intro t ht
      by_cases h : t = m
      · subst h; simpa using hb
      · rw [Function.update_of_ne h]; exact hbs t (by omega)
    · have e : Pw φ (Function.update as m a) (Function.update bs m b) m = Pw φ as bs m :=
        Pw_congr _ _ _ _ m (fun t ht => by
          rw [Function.update_of_ne (Nat.ne_of_lt ht), Function.update_of_ne (Nat.ne_of_lt ht)]
          exact ⟨rfl, rfl⟩)
      simp only [Pw, Function.update_self, e]

theorem SB.lba {τ : PushoutI φ} (h : SB τ) : ∀ α : A 0, α ∉ (φ 0).range →
    LBA (τ * PushoutI.of 0 α) ∧ ∀ P : PushoutI φ, LBA P → LBA (τ * PushoutI.of 0 α * P) := by
  induction h with
  | one b hb =>
    intro α hα
    exact ⟨LBA.one b α hb hα, fun P hP => LBA.cons b α hb hα P hP⟩
  | snoc τ₀ a₁ b₁ ha₁ hb₁ _ ih =>
    intro α hα
    refine ⟨?_, fun P hP => ?_⟩
    · have := (ih a₁ ha₁).2 _ (LBA.one b₁ α hb₁ hα)
      simpa [mul_assoc] using this
    · have := (ih a₁ ha₁).2 _ (LBA.cons b₁ α hb₁ hα P hP)
      simpa [mul_assoc] using this

theorem SB.mul_base {τ : PushoutI φ} (h : SB τ) (k : H) : SB (τ * PushoutI.base φ k) := by
  cases h with
  | one b hb =>
    rw [← PushoutI.of_apply_eq_base φ 1, ← map_mul]
    refine SB.one _ (fun hc => hb ?_)
    have := mul_mem hc (inv_mem (⟨k, rfl⟩ : φ 1 k ∈ (φ 1).range))
    simpa using this
  | snoc τ₀ a₁ b₁ ha₁ hb₁ h₀ =>
    rw [← PushoutI.of_apply_eq_base φ 1, mul_assoc, ← map_mul]
    refine SB.snoc τ₀ a₁ _ ha₁ (fun hc => hb₁ ?_) h₀
    have := mul_mem hc (inv_mem (⟨k, rfl⟩ : φ 1 k ∈ (φ 1).range))
    simpa using this

theorem exists_LBA (hφ : ∀ i, Function.Injective (φ i)) (a₀ : A 0) (ha₀ : a₀ ∉ (φ 0).range)
    (b₀ : A 1) (hb₀ : b₀ ∉ (φ 1).range) (q : PushoutI φ) (hq : q ∉ (PushoutI.base φ).range) :
    ∃ y ∈ Subgroup.normalClosure ({q} : Set (PushoutI φ)), LBA y := by
  have hqn : q ∈ Subgroup.normalClosure ({q} : Set (PushoutI φ)) :=
    Subgroup.subset_normalClosure (Set.mem_singleton q)
  have hb₀i : b₀⁻¹ ∉ (φ 1).range := fun h => hb₀ (by simpa using inv_mem h)
  have ha₀i : a₀⁻¹ ∉ (φ 0).range := fun h => ha₀ (by simpa using inv_mem h)
  rcases NFm.all q with (⟨α, rfl⟩ | ⟨a, a', τ, hτ, rfl⟩)
  · have hα : α ∉ (φ 0).range := by
      rintro ⟨h, rfl⟩
      exact hq ⟨h, (PushoutI.of_apply_eq_base φ 0 h).symm⟩
    refine ⟨PushoutI.of 1 b₀ * PushoutI.of 0 α * (PushoutI.of 1 b₀)⁻¹ * PushoutI.of 0 α,
      Subgroup.mul_mem _ (Subgroup.Normal.conj_mem inferInstance _ hqn _) hqn, ?_⟩
    have := LBA.cons b₀ α hb₀ hα _ (LBA.one b₀⁻¹ α hb₀i hα)
    simpa [mul_assoc] using this
  · set q₁ : PushoutI φ := τ * PushoutI.of 0 (a' * a) with hq₁
    have hq₁n : q₁ ∈ Subgroup.normalClosure
        ({PushoutI.of 0 a * τ * PushoutI.of 0 a'} : Set (PushoutI φ)) := by
      have := Subgroup.Normal.conj_mem (inferInstance :
        (Subgroup.normalClosure ({PushoutI.of 0 a * τ * PushoutI.of 0 a'} :
          Set (PushoutI φ))).Normal) _ hqn (PushoutI.of 0 a)⁻¹
      have e : (PushoutI.of (φ := φ) 0 a)⁻¹ * (PushoutI.of 0 a * τ * PushoutI.of 0 a') *
          (PushoutI.of 0 a)⁻¹⁻¹ = q₁ := by
        simp [hq₁, mul_assoc]
      rw [e] at this
      exact this
    by_cases hα : a' * a ∈ (φ 0).range
    · obtain ⟨k, hk⟩ := hα
      have hsb : SB q₁ := by
        rw [hq₁, ← hk, PushoutI.of_apply_eq_base]
        exact hτ.mul_base k
      refine ⟨q₁ * (PushoutI.of 0 a₀ * q₁ * (PushoutI.of 0 a₀)⁻¹),
        Subgroup.mul_mem _ hq₁n (Subgroup.Normal.conj_mem inferInstance _ hq₁n _), ?_⟩
      have := (hsb.lba a₀ ha₀).2 _ (hsb.lba a₀⁻¹ ha₀i).1
      simpa [mul_assoc] using this
    · exact ⟨q₁, hq₁n, (hτ.lba _ hα).1⟩

theorem fin_lnf (hφ : ∀ i, Function.Injective (φ i)) [hfin : ∀ i, Finite (A i)]
    (hns : ∀ i, ¬ Function.Surjective (φ i)) :
    OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) ⊆
      Set.range (PushoutI.base φ) := by
  intro x hx
  by_contra hxb
  obtain ⟨a₀, ha₀⟩ : ∃ a : A 0, a ∉ (φ 0).range := by
    by_contra h
    push_neg at h
    exact hns 0 (fun a => h a)
  obtain ⟨b₀, hb₀⟩ : ∃ b : A 1, b ∉ (φ 1).range := by
    by_contra h
    push_neg at h
    exact hns 1 (fun b => h b)
  obtain ⟨y, hy, hlba⟩ := exists_LBA hφ a₀ ha₀ b₀ hb₀ x (fun ⟨h, e⟩ => hxb ⟨h, e⟩)
  obtain ⟨m, a, b, hm, ha, hb, rfl⟩ := hlba.toSeq
  exact stallings hφ m hm a b ha hb (normalClosure_le_lnf hx hy)

section Quot

variable (N : Subgroup (PushoutI φ)) [hN : N.Normal]

abbrev Fq (i : Fin 2) : Subgroup (PushoutI φ ⧸ N) :=
  ((QuotientGroup.mk' N).comp (PushoutI.of i)).range

abbrev Hq : Subgroup (PushoutI φ ⧸ N) :=
  ((QuotientGroup.mk' N).comp (PushoutI.base φ)).range

theorem Hq_le (i : Fin 2) : Hq N ≤ Fq N i := by
  rintro _ ⟨h, rfl⟩
  exact ⟨φ i h, by simp [PushoutI.of_apply_eq_base]⟩

abbrev ψq (i : Fin 2) : ↥(Hq N) →* ↥(Fq N i) := Subgroup.inclusion (Hq_le N i)

def πQ : PushoutI φ →* PushoutI (ψq N) :=
  PushoutI.lift
    (fun i => (PushoutI.of (φ := ψq N) i).comp
      ((QuotientGroup.mk' N).comp (PushoutI.of i)).rangeRestrict)
    ((PushoutI.base (ψq N)).comp ((QuotientGroup.mk' N).comp (PushoutI.base φ)).rangeRestrict)
    (by
      intro i
      ext h
      simp only [MonoidHom.comp_apply]
      rw [← PushoutI.of_apply_eq_base (ψq N) i]
      congr 1
      ext
      simp [PushoutI.of_apply_eq_base])

def ϖQ : PushoutI (ψq N) →* PushoutI φ ⧸ N :=
  PushoutI.lift (fun i => (Fq N i).subtype) (Hq N).subtype (by
    intro i
    ext x
    rfl)

theorem ϖQ_πQ (g : PushoutI φ) : ϖQ N (πQ N g) = QuotientGroup.mk' N g := by
  have : (ϖQ N).comp (πQ N) = QuotientGroup.mk' N := by
    apply PushoutI.hom_ext
    · intro i
      ext a
      simp [ϖQ, πQ]
    · ext h
      simp [ϖQ, πQ]
  exact DFunLike.congr_fun this g

theorem πQ_surj : Function.Surjective (πQ N) := by
  intro y
  induction y using PushoutI.induction_on with
  | of i x =>
    obtain ⟨_, ⟨a, rfl⟩⟩ := x
    exact ⟨PushoutI.of i a, by simp [πQ]; rfl⟩
  | base x =>
    obtain ⟨_, ⟨h, rfl⟩⟩ := x
    exact ⟨PushoutI.base φ h, by simp [πQ]; rfl⟩
  | mul x y hx hy =>
    obtain ⟨g₁, rfl⟩ := hx
    obtain ⟨g₂, rfl⟩ := hy
    exact ⟨g₁ * g₂, map_mul _ _ _⟩

theorem lnf_le_HN [hNf : N.FiniteIndex]
    (hA : ∀ i, ¬ (PushoutI.of (φ := φ) i).range ≤ (PushoutI.base φ).range ⊔ N)
    (x : PushoutI φ)
    (hx : x ∈ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ)) :
    x ∈ (PushoutI.base φ).range ⊔ N := by
  haveI : Finite (PushoutI φ ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hinj : ∀ i, Function.Injective (ψq N i) := fun i => Subgroup.inclusion_injective _
  have hns : ∀ i, ¬ Function.Surjective (ψq N i) := by
    intro i hs
    apply hA i
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨_, ⟨h, rfl⟩⟩, hh⟩ := hs ⟨QuotientGroup.mk' N (PushoutI.of i a), ⟨a, rfl⟩⟩
    have h1 : QuotientGroup.mk' N (PushoutI.base φ h) = QuotientGroup.mk' N (PushoutI.of i a) :=
      congrArg Subtype.val hh
    have h2 : (PushoutI.base φ h)⁻¹ * PushoutI.of i a ∈ N := by
      rw [← QuotientGroup.eq]; exact h1
    have : PushoutI.of i a = PushoutI.base φ h * ((PushoutI.base φ h)⁻¹ * PushoutI.of i a) := by
      simp
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨h, rfl⟩) (Subgroup.mem_sup_right h2)
  have h3 := fin_lnf hinj hns (lnf_map_surj (πQ N) (πQ_surj N) hx)
  obtain ⟨⟨_, ⟨h, rfl⟩⟩, hh⟩ := h3
  have h4 := congrArg (ϖQ N) hh
  rw [ϖQ_πQ] at h4
  have h5 : QuotientGroup.mk' N (PushoutI.base φ h) = QuotientGroup.mk' N x := by
    rw [← h4]; simp [ϖQ]
  have h6 : (PushoutI.base φ h)⁻¹ * x ∈ N := by
    rw [← QuotientGroup.eq]; exact h5
  have : x = PushoutI.base φ h * ((PushoutI.base φ h)⁻¹ * x) := by simp
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨h, rfl⟩) (Subgroup.mem_sup_right h6)

end Quot

section NL

variable {aa : Fin 2 → A 0} {σ : PushoutI φ}

theorem nonlaw_FF (hφ : ∀ i, Function.Injective (φ i)) (ha : ∀ i, aa i ∉ (φ 0).range)
    (hne : ∀ i j, i ≠ j → (aa i)⁻¹ * aa j ∉ (φ 0).range) (hσ : Red 1 1 σ) (k : ℕ)
    (w : FreeGroup (Fin k)) (hw : w ≠ 1) : FreeGroup.lift (FF aa σ) w ≠ 1 := by
  have hw' : w.toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  have := prod_ne_one hφ ha hne hσ w.toWord FreeGroup.isReduced_toWord hw'
  rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  exact this

theorem FF_mem_normal (Nrm : Subgroup (PushoutI φ)) [hn : Nrm.Normal] (hσ : σ ∈ Nrm) {k : ℕ}
    (i : Fin k) : FF aa σ i ∈ Nrm := by
  have hgen : ∀ (j : Fin 2) (ε : Bool), gen aa σ j ε ∈ Nrm := by
    intro j ε
    cases ε
    · have h1 := hn.conj_mem _ (Nrm.inv_mem hσ) (PushoutI.of 0 (aa j))
      have := Nrm.mul_mem hσ h1
      simpa [gen, mul_assoc] using this
    · have h1 := hn.conj_mem _ hσ (PushoutI.of 0 (aa j))
      have := Nrm.mul_mem h1 (Nrm.inv_mem hσ)
      simpa [gen, mul_assoc] using this
  exact Nrm.mul_mem (Nrm.mul_mem (Nrm.pow_mem (hgen 0 true) _) (hgen 1 true))
    (Nrm.pow_mem (hgen 0 true) _)

end NL

theorem exists_red11 (a₁ a₂ : A 0) (h₁ : a₁ ∉ (φ 0).range)
    (h₂ : a₂ ∉ (φ 0).range) (h₁₂ : a₁⁻¹ * a₂ ∉ (φ 0).range) (b₀ : A 1) (hb₀ : b₀ ∉ (φ 1).range)
    (x : PushoutI φ) (hx : x ∉ (PushoutI.base φ).range) :
    ∃ σ ∈ Subgroup.normalClosure ({x} : Set (PushoutI φ)), Red 1 1 σ := by
  have hxn : x ∈ Subgroup.normalClosure ({x} : Set (PushoutI φ)) :=
    Subgroup.subset_normalClosure (Set.mem_singleton x)
  have hb₀i : b₀⁻¹ ∉ (φ 1).range := fun h => hb₀ (by simpa using inv_mem h)
  rcases NFm.all x with (⟨α, rfl⟩ | ⟨a, a', τ, hτ, rfl⟩)
  · have hα : α ∉ (φ 0).range := by
      rintro ⟨h, rfl⟩
      exact hx ⟨h, (PushoutI.of_apply_eq_base φ 0 h).symm⟩
    refine ⟨PushoutI.of 1 b₀ * PushoutI.of 0 α * (PushoutI.of 1 b₀)⁻¹,
      Subgroup.Normal.conj_mem inferInstance _ hxn _, ?_⟩
    have := ((Red.single (φ := φ) hb₀).append (by decide) (Red.single hα)).append (by decide)
      (Red.single hb₀i)
    simpa using this
  · set x₁ : PushoutI φ := τ * PushoutI.of 0 (a' * a) with hx₁
    have hx₁n : x₁ ∈ Subgroup.normalClosure
        ({PushoutI.of 0 a * τ * PushoutI.of 0 a'} : Set (PushoutI φ)) := by
      have := Subgroup.Normal.conj_mem (inferInstance :
        (Subgroup.normalClosure ({PushoutI.of 0 a * τ * PushoutI.of 0 a'} :
          Set (PushoutI φ))).Normal) _ hxn (PushoutI.of 0 a)⁻¹
      have e : (PushoutI.of (φ := φ) 0 a)⁻¹ * (PushoutI.of 0 a * τ * PushoutI.of 0 a') *
          (PushoutI.of 0 a)⁻¹⁻¹ = x₁ := by
        simp [hx₁, mul_assoc]
      rw [e] at this
      exact this
    by_cases hα : a' * a ∈ (φ 0).range
    · obtain ⟨k, hk⟩ := hα
      refine ⟨x₁, hx₁n, ?_⟩
      rw [hx₁, ← hk, PushoutI.of_apply_eq_base]
      exact (hτ.mul_base k).red
    ·
      obtain ⟨a₃, ha₃, ha₃α⟩ : ∃ a₃ : A 0, a₃ ∉ (φ 0).range ∧
          a₃ * (a' * a)⁻¹ ∉ (φ 0).range := by
        by_cases h : a₁⁻¹ * (a' * a)⁻¹ ∈ (φ 0).range
        · refine ⟨a₂⁻¹, fun hh => h₂ (by simpa using inv_mem hh), fun hh => h₁₂ ?_⟩
          have := mul_mem h (inv_mem hh)
          simpa [mul_assoc] using this
        · exact ⟨a₁⁻¹, fun hh => h₁ (by simpa using inv_mem hh), h⟩
      have hβ : (a' * a) * a₃⁻¹ ∉ (φ 0).range := fun hh => ha₃α (by
        have := inv_mem hh
        simpa using this)
      refine ⟨x₁ * (PushoutI.of 0 ((a' * a)⁻¹ * a₃) * x₁ * (PushoutI.of 0 ((a' * a)⁻¹ * a₃))⁻¹) *
        x₁⁻¹, ?_, ?_⟩
      · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hx₁n
          (Subgroup.Normal.conj_mem inferInstance _ hx₁n _)) (Subgroup.inv_mem _ hx₁n)
      · have hR := ((((hτ.red).append (by decide) (Red.single ha₃)).append (by decide)
          hτ.red).append (by decide) (Red.single hβ)).append (by decide) hτ.red.inv
        have e : x₁ * (PushoutI.of 0 ((a' * a)⁻¹ * a₃) * x₁ *
            (PushoutI.of 0 ((a' * a)⁻¹ * a₃))⁻¹) * x₁⁻¹ =
            τ * PushoutI.of 0 a₃ * τ * PushoutI.of 0 ((a' * a) * a₃⁻¹) * τ⁻¹ := by
          simp only [hx₁, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
          simp
        rw [e]
        exact hR

theorem NLaw (hφ : ∀ i, Function.Injective (φ i)) (a₁ a₂ : A 0) (h₁ : a₁ ∉ (φ 0).range)
    (h₂ : a₂ ∉ (φ 0).range) (h₁₂ : a₁⁻¹ * a₂ ∉ (φ 0).range) (b₀ : A 1) (hb₀ : b₀ ∉ (φ 1).range)
    (x : PushoutI φ) (hx : x ∉ (PushoutI.base φ).range) (k : ℕ) (w : FreeGroup (Fin k))
    (hw : w ≠ 1) :
    ∃ f : Fin k → PushoutI φ, (∀ i, f i ∈ Subgroup.normalClosure ({x} : Set (PushoutI φ))) ∧
      FreeGroup.lift f w ≠ 1 := by
  obtain ⟨σ, hσn, hσ⟩ := exists_red11 a₁ a₂ h₁ h₂ h₁₂ b₀ hb₀ x hx
  have ha : ∀ i : Fin 2, (![a₁, a₂] : Fin 2 → A 0) i ∉ (φ 0).range := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hne : ∀ i j : Fin 2, i ≠ j →
      ((![a₁, a₂] : Fin 2 → A 0) i)⁻¹ * (![a₁, a₂] : Fin 2 → A 0) j ∉ (φ 0).range := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h₁₂
    · intro h
      apply h₁₂
      have h' : a₂⁻¹ * a₁ ∈ (φ 0).range := h
      have := inv_mem h'
      rw [mul_inv_rev, inv_inv] at this
      exact this
    · exact absurd rfl hij
  exact ⟨FF ![a₁, a₂] σ, fun i => FF_mem_normal _ hσn i, nonlaw_FF hφ ha hne hσ k w hw⟩

theorem lift_mem_of_law (N : Subgroup (PushoutI φ)) [hN : N.Normal] {k : ℕ}
    (w : FreeGroup (Fin k)) (hlawH : ∀ f : Fin k → H, FreeGroup.lift f w = 1)
    (f : Fin k → PushoutI φ) (hfM : ∀ i, f i ∈ (PushoutI.base φ).range ⊔ N) :
    FreeGroup.lift f w ∈ N := by
  have hdec : ∀ i, ∃ h : H, (PushoutI.base φ h)⁻¹ * f i ∈ N := by
    intro i
    have := hfM i
    rw [Subgroup.mem_sup_of_normal_right] at this
    obtain ⟨y, ⟨h, rfl⟩, z, hz, hyz⟩ := this
    exact ⟨h, by rw [← hyz]; simpa using hz⟩
  choose hh hhN using hdec
  let π := QuotientGroup.mk' N
  have e1 : π.comp (FreeGroup.lift f) = FreeGroup.lift (fun i => π (f i)) := by
    ext i; simp
  have e2 : (π.comp (PushoutI.base φ)).comp (FreeGroup.lift hh) =
      FreeGroup.lift (fun i => π (PushoutI.base φ (hh i))) := by
    ext i; simp
  have e3 : (fun i => π (f i)) = fun i => π (PushoutI.base φ (hh i)) := by
    funext i
    have := hhN i
    simp only [π, QuotientGroup.mk'_apply]
    rw [eq_comm, QuotientGroup.eq]
    exact this
  have e4 : π (FreeGroup.lift f w) = 1 := by
    have h5 : π (FreeGroup.lift f w) = (π.comp (FreeGroup.lift f)) w := rfl
    rw [h5, e1, e3, ← e2]
    simp [hlawH hh]
  exact (QuotientGroup.eq_one_iff _).1 e4

theorem exists_char {F₀ : Type} [Group F₀] (S : Subgroup F₀)
    (hcon : ∀ a₁ a₂ : F₀, a₁ ∉ S → a₂ ∉ S → a₁⁻¹ * a₂ ∈ S) :
    ∃ χ : F₀ →* ℤˣ, ∀ a, χ a = 1 ↔ a ∈ S := by
  classical
  refine ⟨MonoidHom.mk' (fun a => if a ∈ S then 1 else -1) ?_, ?_⟩
  · intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb, mul_mem ha hb]
    · have : a * b ∉ S := fun h => hb (by
        have := mul_mem (inv_mem ha) h
        simpa using this)
      simp [ha, hb, this]
    · have : a * b ∉ S := fun h => ha (by
        have := mul_mem h (inv_mem hb)
        simpa using this)
      simp [ha, hb, this]
    · have hai : a⁻¹ ∉ S := fun h => ha (by simpa using inv_mem h)
      have : a * b ∈ S := by
        have := hcon a⁻¹ b hai hb
        simpa using this
      simp [ha, hb, this]
  · intro a
    by_cases ha : a ∈ S
    · simp [ha]
    · simp only [MonoidHom.mk'_apply, if_neg ha, ha, iff_false]
      decide

theorem case22 (hφ : ∀ i, Function.Injective (φ i)) (hns : ∀ i, ¬ Function.Surjective (φ i))
    (hcon : ∀ i, ∀ a₁ a₂ : A i, a₁ ∉ (φ i).range → a₂ ∉ (φ i).range →
      a₁⁻¹ * a₂ ∈ (φ i).range) :
    OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) ⊆
      Set.range (PushoutI.base φ) := by
  classical
  have hχ' : ∀ i, ∃ χ : A i →* ℤˣ, ∀ a, χ a = 1 ↔ a ∈ (φ i).range :=
    fun i => exists_char _ (hcon i)
  choose χ hχ using hχ'
  let ψ₂ : ∀ _ : Fin 2, Unit →* ℤˣ := fun _ => 1
  let π₂ : PushoutI φ →* PushoutI ψ₂ :=
    PushoutI.lift (fun i => (PushoutI.of (φ := ψ₂) i).comp (χ i)) 1 (by
      intro i
      ext h
      simp [(hχ i (φ i h)).2 ⟨h, rfl⟩])
  have hinj₂ : ∀ i, Function.Injective (ψ₂ i) := fun i x y _ => Subsingleton.elim x y
  have hns₂ : ∀ i, ¬ Function.Surjective (ψ₂ i) := by
    intro i hs
    obtain ⟨u, hu⟩ := hs (-1)
    simp [ψ₂] at hu
  have hex : ∀ i, ∃ a : A i, a ∉ (φ i).range := by
    intro i
    by_contra h
    push_neg at h
    exact hns i (fun a => h a)
  have hsurj : Function.Surjective π₂ := by
    intro y
    induction y using PushoutI.induction_on with
    | of i u =>
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, by simp⟩
      · obtain ⟨a, ha⟩ := hex i
        have h1 : χ i a = -1 := by
          rcases Int.units_eq_one_or (χ i a) with h | h
          · exact absurd ((hχ i a).1 h) ha
          · exact h
        exact ⟨PushoutI.of i a, by simp [π₂, h1]⟩
    | base p =>
      refine ⟨1, ?_⟩
      rw [Subsingleton.elim p 1, map_one, map_one]
    | mul y z hy hz =>
      obtain ⟨g₁, rfl⟩ := hy
      obtain ⟨g₂, rfl⟩ := hz
      exact ⟨g₁ * g₂, map_mul _ _ _⟩
  intro x hx
  by_contra hxb
  obtain ⟨a₀, ha₀⟩ := hex 0
  obtain ⟨b₀, hb₀⟩ := hex 1
  obtain ⟨y, hy, hlba⟩ := exists_LBA hφ a₀ ha₀ b₀ hb₀ x (fun ⟨h, e⟩ => hxb ⟨h, e⟩)
  obtain ⟨m, a, b, hm, ha, hb, rfl⟩ := hlba.toSeq
  have h1 := fin_lnf hinj₂ hns₂ (lnf_map_surj π₂ hsurj hx)
  have hx1 : π₂ x = 1 := by
    obtain ⟨p, hp⟩ := h1
    rw [← hp, Subsingleton.elim p 1, map_one]
  have hker : Subgroup.normalClosure ({x} : Set (PushoutI φ)) ≤ π₂.ker :=
    Subgroup.normalClosure_le_normal (by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hx1)
  have hy1 : π₂ (Pw φ a b m) = 1 := hker hy
  have hPw : ∀ t, π₂ (Pw φ a b t) = Pw ψ₂ (fun t => χ 0 (a t)) (fun t => χ 1 (b t)) t := by
    intro t
    induction t with
    | zero => simp [Pw]
    | succ t ih => simp [Pw, ih, π₂]
  have hst := stallings hinj₂ m hm (fun t => χ 0 (a t)) (fun t => χ 1 (b t))
    (by
      intro t ht hc
      obtain ⟨p, hp⟩ := hc
      exact ha t ht ((hχ 0 (a t)).1 (by rw [← hp]; rfl)))
    (by
      intro t ht hc
      obtain ⟨p, hp⟩ := hc
      exact hb t ht ((hχ 1 (b t)).1 (by rw [← hp]; rfl)))
  rw [← hPw m, hy1] at hst
  exact hst (lnfSub (PushoutI ψ₂)).one_mem

theorem nondense_finish (NA NB : Subgroup (PushoutI φ)) [hNA : NA.Normal] [hNAf : NA.FiniteIndex]
    [hNB : NB.Normal] [hNBf : NB.FiniteIndex]
    (hA : ¬ (PushoutI.of (φ := φ) 0).range ≤ (PushoutI.base φ).range ⊔ NA)
    (hB : ¬ (PushoutI.of (φ := φ) 1).range ≤ (PushoutI.base φ).range ⊔ NB)
    [hRF : Group.ResiduallyFinite (PushoutI φ)]
    (x : PushoutI φ)
    (hx : x ∈ OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ))
    {k : ℕ} (w : FreeGroup (Fin k)) (hlawH : ∀ f : Fin k → H, FreeGroup.lift f w = 1)
    (f : Fin k → PushoutI φ)
    (hf : ∀ i, f i ∈ Subgroup.normalClosure ({x} : Set (PushoutI φ)))
    (hfw : FreeGroup.lift f w ≠ 1) : False := by
  apply hfw
  apply Group.eq_one_iff_forall_finiteIndexNormalSubroup
  intro N'
  rw [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff]
  haveI : N'.toSubgroup.Normal := N'.isNormal'
  haveI : N'.toSubgroup.FiniteIndex := N'.isFiniteIndex'
  have hcase : ∀ i, ¬ (PushoutI.of (φ := φ) i).range ≤
      (PushoutI.base φ).range ⊔ (N'.toSubgroup ⊓ NA ⊓ NB) := by
    intro i
    match i with
    | 0 =>
      exact fun h => hA (h.trans (sup_le_sup_left (inf_le_left.trans inf_le_right) _))
    | 1 =>
      exact fun h => hB (h.trans (sup_le_sup_left inf_le_right _))
  have hfN : ∀ i, f i ∈ (PushoutI.base φ).range ⊔ (N'.toSubgroup ⊓ NA ⊓ NB) :=
    fun i => lnf_le_HN _ hcase (f i) (normalClosure_le_lnf hx (hf i))
  have := lift_mem_of_law (N'.toSubgroup ⊓ NA ⊓ NB) w hlawH f hfN
  exact (inf_le_left.trans inf_le_left : N'.toSubgroup ⊓ NA ⊓ NB ≤ N'.toSubgroup) this

theorem main_of_nondense (hφ : ∀ i, Function.Injective (φ i))
    (hns : ∀ i, ¬ Function.Surjective (φ i))
    [hRF : Group.ResiduallyFinite (PushoutI φ)]
    (hlaw : OMA.S_kourovka_19_6b_lower_near_frattini.HasLaw H)
    (hnd : ∀ i : Fin 2, ∃ N' : Subgroup (PushoutI φ), N'.Normal ∧ N'.FiniteIndex ∧
      ¬ (PushoutI.of (φ := φ) i).range ≤ (PushoutI.base φ).range ⊔ N') :
    OMA.S_kourovka_19_6b_lower_near_frattini.lowerNearFrattini (PushoutI φ) ⊆
      Set.range (PushoutI.base φ) := by
  obtain ⟨NA, hNA, hNAf, hA⟩ := hnd 0
  obtain ⟨NB, hNB, hNBf, hB⟩ := hnd 1
  have hex : ∀ i, ∃ a : A i, a ∉ (φ i).range := by
    intro i
    by_contra h
    push_neg at h
    exact hns i (fun a => h a)
  obtain ⟨a₀, ha₀⟩ := hex 0
  obtain ⟨b₀, hb₀⟩ := hex 1
  intro x hx
  by_contra hxb
  have hxb' : x ∉ (PushoutI.base φ).range := fun ⟨h, e⟩ => hxb ⟨h, e⟩
  obtain ⟨k, w, hw, hlawH⟩ := hlaw
  by_cases h3A : ∃ a₁ a₂ : A 0, a₁ ∉ (φ 0).range ∧ a₂ ∉ (φ 0).range ∧ a₁⁻¹ * a₂ ∉ (φ 0).range
  · obtain ⟨a₁, a₂, h₁, h₂, h₁₂⟩ := h3A
    obtain ⟨f, hf, hfw⟩ := NLaw hφ a₁ a₂ h₁ h₂ h₁₂ b₀ hb₀ x hxb' k w hw
    exact nondense_finish NA NB hA hB x hx w hlawH f hf hfw
  · by_cases h3B : ∃ b₁ b₂ : A 1, b₁ ∉ (φ 1).range ∧ b₂ ∉ (φ 1).range ∧
        b₁⁻¹ * b₂ ∉ (φ 1).range
    · obtain ⟨b₁, b₂, hb₁, hb₂, hb₁₂⟩ := h3B
      have hΘ'Θ : ∀ z, Θ' φ (Θ φ z) = z := fun z => DFunLike.congr_fun (Θ'_Θ φ) z
      have hΘΘ' : ∀ z, Θ φ (Θ' φ z) = z := fun z => DFunLike.congr_fun (Θ_Θ' φ) z
      have hx' : Θ φ x ∉ (PushoutI.base (φs φ)).range := by
        rintro ⟨h, e⟩
        apply hxb'
        refine ⟨h, ?_⟩
        have := congrArg (Θ' φ) e
        rw [hΘ'Θ] at this
        rw [← this]
        simp [Θ']
      obtain ⟨f', hf', hfw'⟩ := NLaw (φ := φs φ) (fun i => hφ (1 - i)) b₁ b₂ hb₁ hb₂ hb₁₂
        a₀ ha₀ (Θ φ x) hx' k w hw
      have hsurj : Function.Surjective (Θ' φ) := fun z => ⟨Θ φ z, hΘ'Θ z⟩
      have hf : ∀ i, Θ' φ (f' i) ∈ Subgroup.normalClosure ({x} : Set (PushoutI φ)) := by
        intro i
        have h1 : Θ' φ (f' i) ∈ (Subgroup.normalClosure ({Θ φ x} : Set (PushoutI (φs φ)))).map
            (Θ' φ) := Subgroup.mem_map_of_mem _ (hf' i)
        rw [Subgroup.map_normalClosure _ _ hsurj, Set.image_singleton, hΘ'Θ] at h1
        exact h1
      have hfw : FreeGroup.lift (fun i => Θ' φ (f' i)) w ≠ 1 := by
        have e : (Θ' φ).comp (FreeGroup.lift f') = FreeGroup.lift (fun i => Θ' φ (f' i)) := by
          ext i; simp
        rw [← e]
        intro h
        apply hfw'
        have := congrArg (Θ φ) h
        simpa [hΘΘ'] using this
      exact nondense_finish NA NB hA hB x hx w hlawH _ hf hfw
    · push_neg at h3A h3B
      exact hxb (case22 hφ hns (fun i => match i with
        | 0 => h3A
        | 1 => h3B) hx)

end K196

theorem OMA.solution : type_of% @OMA.S_kourovka_19_6b_lower_near_frattini.main := by
  intro A _ H _ φ hφ hns hRF hlaw
  by_cases hd : ∃ i : Fin 2, ∀ N' : Subgroup (Monoid.PushoutI φ), N'.Normal → N'.FiniteIndex →
      (Monoid.PushoutI.of (φ := φ) i).range ≤ (Monoid.PushoutI.base φ).range ⊔ N'
  · exact K196.main_of_dense hφ hns hlaw hd
  · push_neg at hd
    refine K196.main_of_nondense hφ hns hlaw (fun i => ?_)
    obtain ⟨N', h1, h2, h3⟩ := hd i
    exact ⟨N', h1, h2, h3⟩
