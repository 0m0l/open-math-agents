import OMAStatements.S_arxiv_2512_04807
import Mathlib

open OMA.S_arxiv_2512_04807

private def capSet {α : Type*} (V : Finset α) (w : α → α → ℝ) (x y : α) : Set ℝ :=
  {E : ℝ | ∃ f : α → ℝ, f x = 1 ∧ f y = 0 ∧ E = dirichletEnergy V w f}

private lemma dirichletEnergy_nonneg {α : Type*} (V : Finset α) (w : α → α → ℝ)
    (hw : IsConductance V w) (f : α → ℝ) : 0 ≤ dirichletEnergy V w f := by
  unfold dirichletEnergy
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro u hu
  apply Finset.sum_nonneg
  intro v hv
  exact mul_nonneg (hw.1 u hu v hv) (sq_nonneg _)

private lemma capSet_nonempty {α : Type*} [DecidableEq α] (V : Finset α) (w : α → α → ℝ)
    {x y : α} (hxy : x ≠ y) : (capSet V w x y).Nonempty :=
  ⟨dirichletEnergy V w (fun u => if u = x then 1 else 0),
    ⟨fun u => if u = x then 1 else 0, by simp, by simp [hxy.symm], rfl⟩⟩

private lemma capSet_bddBelow {α : Type*} (V : Finset α) (w : α → α → ℝ)
    (hw : IsConductance V w) (x y : α) : BddBelow (capSet V w x y) := by
  refine ⟨0, ?_⟩
  rintro E ⟨f, -, -, rfl⟩
  exact dirichletEnergy_nonneg V w hw f

private lemma dirichletEnergy_affine {α : Type*} (V : Finset α) (w : α → α → ℝ)
    (a b : ℝ) (f : α → ℝ) :
    dirichletEnergy V w (fun u => a * f u + b) = a ^ 2 * dirichletEnergy V w f := by
  unfold dirichletEnergy
  have hterm : ∀ u v, w u v * ((a * f u + b) - (a * f v + b)) ^ 2 =
      a ^ 2 * (w u v * (f u - f v) ^ 2) := by
    intro u v; ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma dirichletEnergy_const {α : Type*} (V : Finset α) (w : α → α → ℝ) (c : ℝ) :
    dirichletEnergy V w (fun _ => c) = 0 := by
  unfold dirichletEnergy
  simp

private lemma dirichletEnergy_congr {α : Type*} (V : Finset α) (w : α → α → ℝ)
    {f g : α → ℝ} (hfg : ∀ u ∈ V, f u = g u) :
    dirichletEnergy V w f = dirichletEnergy V w g := by
  unfold dirichletEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [hfg u hu, hfg v hv]

private lemma capSet_symm {α : Type*} (V : Finset α) (w : α → α → ℝ) (x y : α) :
    capSet V w x y = capSet V w y x := by
  ext E
  constructor
  · rintro ⟨f, hfx, hfy, rfl⟩
    refine ⟨fun u => (-1 : ℝ) * f u + 1, by linarith, by linarith, ?_⟩
    rw [dirichletEnergy_affine]; ring
  · rintro ⟨f, hfy, hfx, rfl⟩
    refine ⟨fun u => (-1 : ℝ) * f u + 1, by linarith, by linarith, ?_⟩
    rw [dirichletEnergy_affine]; ring

private lemma effRes_symm {α : Type*} (V : Finset α) (w : α → α → ℝ) (x y : α) :
    effRes V w x y = effRes V w y x := by
  unfold effRes
  classical
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp only [h, h', ↓reduceIte]
    change (sInf (capSet V w x y))⁻¹ = (sInf (capSet V w y x))⁻¹
    rw [capSet_symm]

private lemma term_le_double_energy {α : Type*} [DecidableEq α] (V : Finset α) (w : α → α → ℝ)
    (hw : IsConductance V w) (f : α → ℝ) {u v : α} (hu : u ∈ V) (hv : v ∈ V) :
    w u v * (f u - f v) ^ 2 ≤ 2 * dirichletEnergy V w f := by
  unfold dirichletEnergy
  have h1 : w u v * (f u - f v) ^ 2 ≤ ∑ b ∈ V, w u b * (f u - f b) ^ 2 :=
    Finset.single_le_sum (f := fun b => w u b * (f u - f b) ^ 2)
      (fun b hb => mul_nonneg (hw.1 u hu b hb) (sq_nonneg _)) hv
  have h2 : ∑ b ∈ V, w u b * (f u - f b) ^ 2 ≤ ∑ a ∈ V, ∑ b ∈ V, w a b * (f a - f b) ^ 2 :=
    Finset.single_le_sum (f := fun a => ∑ b ∈ V, w a b * (f a - f b) ^ 2)
      (fun a ha => Finset.sum_nonneg fun b hb => mul_nonneg (hw.1 a ha b hb) (sq_nonneg _)) hu
  linarith

private lemma energy_pos_of_reachable {α : Type*} [DecidableEq α] (V : Finset α) (w : α → α → ℝ)
    (hw : IsConductance V w) {x y : α}
    (hreach : Relation.ReflTransGen (fun u v => u ∈ V ∧ v ∈ V ∧ 0 < w u v) x y) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : α → ℝ, c * (f x - f y) ^ 2 ≤ dirichletEnergy V w f := by
  induction hreach with
  | refl =>
    exact ⟨1, one_pos, fun f => by simpa using dirichletEnergy_nonneg V w hw f⟩
  | @tail b d hxb hbd ih =>
    obtain ⟨c₁, hc₁, h1⟩ := ih
    obtain ⟨hb, hd, hwb⟩ := hbd
    refine ⟨min c₁ (w b d / 2) / 4, by positivity, fun f => ?_⟩
    set c := min c₁ (w b d / 2)
    have hcb : c ≤ c₁ := min_le_left _ _
    have hcd : c ≤ w b d / 2 := min_le_right _ _
    have h_a : c * (f x - f b) ^ 2 ≤ dirichletEnergy V w f := by
      have := h1 f
      have hsq : 0 ≤ (f x - f b) ^ 2 := sq_nonneg _
      nlinarith
    have h_b : c * (f b - f d) ^ 2 ≤ dirichletEnergy V w f := by
      have := term_le_double_energy V w hw f hb hd
      have hsq : 0 ≤ (f b - f d) ^ 2 := sq_nonneg _
      nlinarith
    have htri : (f x - f d) ^ 2 ≤ 2 * (f x - f b) ^ 2 + 2 * (f b - f d) ^ 2 := by
      nlinarith [sq_nonneg ((f x - f b) - (f b - f d))]
    have hsum : 2 * c * (f x - f b) ^ 2 + 2 * c * (f b - f d) ^ 2 ≤ 4 * dirichletEnergy V w f := by
      linarith
    nlinarith [show 0 < c by positivity]

private lemma sInf_capSet_pos {α : Type*} [DecidableEq α] (V : Finset α) (w : α → α → ℝ)
    (hw : IsConductance V w) (hconn : IsConnected V w)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    0 < sInf (capSet V w x y) := by
  obtain ⟨c, hc, hbound⟩ := energy_pos_of_reachable V w hw (hconn x hx y hy)
  have hle : c ≤ sInf (capSet V w x y) := by
    apply le_csInf (capSet_nonempty V w hxy)
    rintro E ⟨f, hfx, hfy, rfl⟩
    have := hbound f
    rw [hfx, hfy] at this
    linarith
  linarith

private lemma glue_energy_split {α : Type*} [DecidableEq α] (V₁ V₂ : Finset α) (z : α)
    (w₁ w₂ : α → α → ℝ) (hinter : V₁ ∩ V₂ = {z})
    (hw₁ : IsConductance V₁ w₁) (hw₂ : IsConductance V₂ w₂) (f : α → ℝ) :
    dirichletEnergy (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) f =
      dirichletEnergy V₁ w₁ f + dirichletEnergy V₂ w₂ f := by
  have hz₁ : z ∈ V₁ := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self z)).1
  have hz₂ : z ∈ V₂ := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self z)).2
  have hmem_inter : ∀ u, u ∈ V₁ → u ∈ V₂ → u = z := fun u h1 h2 => by
    have : u ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [hinter, Finset.mem_singleton] at this
    exact this
  let term := fun u v => glueConductance V₁ V₂ w₁ w₂ u v * (f u - f v) ^ 2
  have hterm_eq : ∀ u v, term u v =
      (if u ∈ V₁ ∧ v ∈ V₁ then w₁ u v * (f u - f v) ^ 2 else 0) +
      (if u ∈ V₂ ∧ v ∈ V₂ then w₂ u v * (f u - f v) ^ 2 else 0) := by
    intro u v
    unfold term glueConductance
    classical
    by_cases h1 : u ∈ V₁ ∧ v ∈ V₁
    · by_cases h2 : u ∈ V₂ ∧ v ∈ V₂
      · have huz := hmem_inter u h1.1 h2.1
        have hvz := hmem_inter v h1.2 h2.2
        rw [huz, hvz]
        simp [hz₁, hz₂, hw₁.2.2 z hz₁, hw₂.2.2 z hz₂]
      · simp [h1, h2]
    · by_cases h2 : u ∈ V₂ ∧ v ∈ V₂
      · simp [h1, h2]
      · simp [h1, h2]
  have hsum : ∑ u ∈ V₁ ∪ V₂, ∑ v ∈ V₁ ∪ V₂, term u v =
      (∑ u ∈ V₁, ∑ v ∈ V₁, w₁ u v * (f u - f v) ^ 2) +
      (∑ u ∈ V₂, ∑ v ∈ V₂, w₂ u v * (f u - f v) ^ 2) := by
    simp_rw [hterm_eq, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := V₁) (s₂ := V₂))]
      · apply Finset.sum_congr rfl; intro u hu
        rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := V₁) (s₂ := V₂))]
        · apply Finset.sum_congr rfl; intro v hv; simp [hu, hv]
        · intro v _ hv; simp [hv]
      · intro u _ hu; simp [hu]
    · rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := V₁) (s₂ := V₂))]
      · apply Finset.sum_congr rfl; intro u hu
        rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := V₁) (s₂ := V₂))]
        · apply Finset.sum_congr rfl; intro v hv; simp [hu, hv]
        · intro v _ hv; simp [hv]
      · intro u _ hu; simp [hu]
  unfold dirichletEnergy
  change (1 / 2 : ℝ) * ∑ u ∈ V₁ ∪ V₂, ∑ v ∈ V₁ ∪ V₂, term u v = _
  rw [hsum]
  ring

private lemma effRes_same_side {α : Type*} [DecidableEq α] (V₁ V₂ : Finset α) (z : α)
    (w₁ w₂ : α → α → ℝ) (hinter : V₁ ∩ V₂ = {z})
    (hw₁ : IsConductance V₁ w₁) (hw₂ : IsConductance V₂ w₂)
    {x y : α} (hx : x ∈ V₁) (hy : y ∈ V₁) :
    effRes (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) x y = effRes V₁ w₁ x y := by
  unfold effRes
  classical
  by_cases hxy : x = y
  · simp [hxy]
  simp only [hxy, ↓reduceIte]
  congr 1
  change sInf (capSet (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) x y) = sInf (capSet V₁ w₁ x y)
  have hmem_inter : ∀ u, u ∈ V₁ → u ∈ V₂ → u = z := fun u h1 h2 => by
    have : u ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [hinter, Finset.mem_singleton] at this
    exact this
  apply le_antisymm
  · apply le_csInf (capSet_nonempty V₁ w₁ hxy)
    rintro E ⟨g, hgx, hgy, rfl⟩
    let f : α → ℝ := fun u => if u ∈ V₁ then g u else g z
    have hfx : f x = 1 := by simp [f, hx, hgx]
    have hfy : f y = 0 := by simp [f, hy, hgy]
    have hf1 : dirichletEnergy V₁ w₁ f = dirichletEnergy V₁ w₁ g :=
      dirichletEnergy_congr V₁ w₁ fun u hu => by simp [f, hu]
    have hf2 : dirichletEnergy V₂ w₂ f = 0 := by
      rw [dirichletEnergy_congr V₂ w₂ (g := fun _ => g z)]
      · exact dirichletEnergy_const V₂ w₂ (g z)
      · intro u hu
        by_cases hu1 : u ∈ V₁
        · simp [f, hmem_inter u hu1 hu]
        · simp [f, hu1]
    have hfeq : dirichletEnergy (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) f = dirichletEnergy V₁ w₁ g := by
      rw [glue_energy_split V₁ V₂ z w₁ w₂ hinter hw₁ hw₂ f, hf1, hf2, add_zero]
    exact csInf_le (by
      refine ⟨0, ?_⟩
      rintro E' ⟨f', -, -, rfl⟩
      rw [glue_energy_split V₁ V₂ z w₁ w₂ hinter hw₁ hw₂ f']
      exact add_nonneg (dirichletEnergy_nonneg V₁ w₁ hw₁ f') (dirichletEnergy_nonneg V₂ w₂ hw₂ f'))
      ⟨f, hfx, hfy, hfeq.symm⟩
  · apply le_csInf (capSet_nonempty (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) hxy)
    rintro E ⟨f, hfx, hfy, rfl⟩
    rw [glue_energy_split V₁ V₂ z w₁ w₂ hinter hw₁ hw₂ f]
    have h1 : sInf (capSet V₁ w₁ x y) ≤ dirichletEnergy V₁ w₁ f :=
      csInf_le (capSet_bddBelow V₁ w₁ hw₁ x y) ⟨f, hfx, hfy, rfl⟩
    have h2 : 0 ≤ dirichletEnergy V₂ w₂ f := dirichletEnergy_nonneg V₂ w₂ hw₂ f
    linarith

private lemma glue_comm {α : Type*} [DecidableEq α] (V₁ V₂ : Finset α) (z : α)
    (w₁ w₂ : α → α → ℝ) (hinter : V₁ ∩ V₂ = {z})
    (hw₁ : IsConductance V₁ w₁) (hw₂ : IsConductance V₂ w₂) :
    glueConductance V₁ V₂ w₁ w₂ = glueConductance V₂ V₁ w₂ w₁ := by
  have hz₁ : z ∈ V₁ := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self z)).1
  have hz₂ : z ∈ V₂ := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self z)).2
  ext x y
  unfold glueConductance
  classical
  by_cases h1 : x ∈ V₁ ∧ y ∈ V₁
  · by_cases h2 : x ∈ V₂ ∧ y ∈ V₂
    · have hx : x = z := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩)
      have hy : y = z := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h1.2, h2.2⟩)
      rw [hx, hy]
      simp [hz₁, hz₂, hw₁.2.2 z hz₁, hw₂.2.2 z hz₂]
    · simp [h1, h2]
  · by_cases h2 : x ∈ V₂ ∧ y ∈ V₂
    · simp [h1, h2]
    · simp [h1, h2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_04807.main := by
  intro α inst V₁ V₂ z w₁ w₂ hinter hw₁ hconn₁ hw₂ hconn₂ x hx y hy
  have hz₁ : z ∈ V₁ := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self z)).1
  have hz₂ : z ∈ V₂ := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self z)).2
  have hmem_inter : ∀ u, u ∈ V₁ → u ∈ V₂ → u = z := fun u h1 h2 =>
    Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h1, h2⟩)
  by_cases h1 : x ∈ V₁ ∧ y ∈ V₁
  · simp only [h1]
    exact effRes_same_side V₁ V₂ z w₁ w₂ hinter hw₁ hw₂ h1.1 h1.2
  simp only [h1]
  by_cases h2 : x ∈ V₂ ∧ y ∈ V₂
  · simp only [h2]
    have hcomm := glue_comm V₁ V₂ z w₁ w₂ hinter hw₁ hw₂
    rw [hcomm, Finset.union_comm]
    exact effRes_same_side V₂ V₁ z w₂ w₁ (by rw [Finset.inter_comm, hinter]) hw₂ hw₁ h2.1 h2.2
  simp only [h2]
  -- Cross-side helper: x ∈ V₁ \ {z}, y ∈ V₂ \ {z}
  have cross : ∀ a ∈ V₁, ∀ b ∈ V₂, a ≠ z → b ≠ z →
      effRes (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) a b =
        effRes V₁ w₁ a z + effRes V₂ w₂ z b := by
    intro a ha b hb haz hbz
    have hab : a ≠ b := by
      intro heq; subst heq; exact haz (hmem_inter a ha hb)
    have hC1_pos : 0 < sInf (capSet V₁ w₁ a z) := sInf_capSet_pos V₁ w₁ hw₁ hconn₁ ha hz₁ haz
    have hC2_pos : 0 < sInf (capSet V₂ w₂ z b) := sInf_capSet_pos V₂ w₂ hw₂ hconn₂ hz₂ hb hbz.symm
    set C₁ := sInf (capSet V₁ w₁ a z)
    set C₂ := sInf (capSet V₂ w₂ z b)
    have hCsum_pos : 0 < C₁ + C₂ := by linarith
    have hC_eq : sInf (capSet (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) a b) =
        C₁ * C₂ / (C₁ + C₂) := by
      apply le_antisymm
      · apply le_of_forall_pos_lt_add
        intro ε hε
        have h1_ex : ∃ E₁ ∈ capSet V₁ w₁ a z, E₁ < C₁ + ε :=
          exists_lt_of_csInf_lt (capSet_nonempty V₁ w₁ haz) (by linarith)
        have h2_ex : ∃ E₂ ∈ capSet V₂ w₂ z b, E₂ < C₂ + ε :=
          exists_lt_of_csInf_lt (capSet_nonempty V₂ w₂ hbz.symm) (by linarith)
        obtain ⟨_, ⟨g₁, hg₁a, hg₁z, rfl⟩, hE₁⟩ := h1_ex
        obtain ⟨_, ⟨g₂, hg₂z, hg₂b, rfl⟩, hE₂⟩ := h2_ex
        set s := C₁ / (C₁ + C₂)
        let f : α → ℝ := fun u => if u ∈ V₁ then s + (1 - s) * g₁ u else s * g₂ u
        have hfa : f a = 1 := by simp [f, ha, hg₁a]
        have hfb_not : b ∉ V₁ := fun hb1 => hbz (hmem_inter b hb1 hb)
        have hfb : f b = 0 := by simp [f, hfb_not, hg₂b]
        have hf1 : dirichletEnergy V₁ w₁ f = (1 - s) ^ 2 * dirichletEnergy V₁ w₁ g₁ := by
          rw [dirichletEnergy_congr V₁ w₁ (g := fun u => (1 - s) * g₁ u + s)]
          · exact dirichletEnergy_affine V₁ w₁ (1 - s) s g₁
          · intro u hu; simp [f, hu]; ring
        have hf2 : dirichletEnergy V₂ w₂ f = s ^ 2 * dirichletEnergy V₂ w₂ g₂ := by
          rw [dirichletEnergy_congr V₂ w₂ (g := fun u => s * g₂ u + 0)]
          · exact dirichletEnergy_affine V₂ w₂ s 0 g₂
          · intro u hu
            by_cases hu1 : u ∈ V₁
            · have huz := hmem_inter u hu1 hu
              subst huz; simp [f, hz₁, hg₁z, hg₂z]
            · simp [f, hu1]
        have hfeq : dirichletEnergy (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) f =
            (1 - s) ^ 2 * dirichletEnergy V₁ w₁ g₁ + s ^ 2 * dirichletEnergy V₂ w₂ g₂ := by
          rw [glue_energy_split V₁ V₂ z w₁ w₂ hinter hw₁ hw₂ f, hf1, hf2]
        have hbdd : BddBelow (capSet (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) a b) := by
          refine ⟨0, ?_⟩
          rintro E ⟨f', -, -, rfl⟩
          rw [glue_energy_split V₁ V₂ z w₁ w₂ hinter hw₁ hw₂ f']
          exact add_nonneg (dirichletEnergy_nonneg V₁ w₁ hw₁ f') (dirichletEnergy_nonneg V₂ w₂ hw₂ f')
        have hle : sInf (capSet (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) a b) ≤
            (1 - s) ^ 2 * dirichletEnergy V₁ w₁ g₁ + s ^ 2 * dirichletEnergy V₂ w₂ g₂ :=
          csInf_le hbdd ⟨f, hfa, hfb, hfeq.symm⟩
        have hs0 : 0 ≤ s := by positivity
        have hs1 : s ≤ 1 := by rw [div_le_one hCsum_pos]; linarith
        have h1ms_sq : (1 - s) ^ 2 ≤ 1 := by nlinarith
        have hs_sq : s ^ 2 ≤ 1 := by nlinarith
        have hquad : (1 - s) ^ 2 * C₁ + s ^ 2 * C₂ = C₁ * C₂ / (C₁ + C₂) := by
          dsimp only [s]; field_simp; ring
        have hcoef : (1 - s) ^ 2 + s ^ 2 ≤ 1 := by nlinarith
        have hcalc : (1 - s) ^ 2 * dirichletEnergy V₁ w₁ g₁ + s ^ 2 * dirichletEnergy V₂ w₂ g₂ <
            C₁ * C₂ / (C₁ + C₂) + ε := by
          have hd1 : dirichletEnergy V₁ w₁ g₁ - C₁ < ε := by linarith
          have hd2 : dirichletEnergy V₂ w₂ g₂ - C₂ < ε := by linarith
          have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos (div_pos hC1_pos hCsum_pos)
          have hstep1 : (1 - s) ^ 2 * (dirichletEnergy V₁ w₁ g₁ - C₁) ≤ (1 - s) ^ 2 * ε :=
            mul_le_mul_of_nonneg_left hd1.le (sq_nonneg _)
          have hstep2 : s ^ 2 * (dirichletEnergy V₂ w₂ g₂ - C₂) < s ^ 2 * ε :=
            mul_lt_mul_of_pos_left hd2 hs_sq_pos
          have hsum_le : ((1 - s) ^ 2 + s ^ 2) * ε ≤ ε := by nlinarith
          nlinarith
        linarith
      · apply le_csInf (capSet_nonempty (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) hab)
        rintro E ⟨f, hfa, hfb, rfl⟩
        rw [glue_energy_split V₁ V₂ z w₁ w₂ hinter hw₁ hw₂ f]
        set t := f z
        have hb1 : (1 - t) ^ 2 * C₁ ≤ dirichletEnergy V₁ w₁ f := by
          by_cases ht1 : t = 1
          · simp [ht1, dirichletEnergy_nonneg V₁ w₁ hw₁ f]
          · have hd : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
            let g₁ : α → ℝ := fun u => (1 - t)⁻¹ * f u + (-(1 - t)⁻¹ * t)
            have hg₁a : g₁ a = 1 := by simp [g₁, hfa]; field_simp; ring
            have hg₁z : g₁ z = 0 := by simp [g₁, t]
            have hE1 : dirichletEnergy V₁ w₁ g₁ = ((1 - t)⁻¹) ^ 2 * dirichletEnergy V₁ w₁ f :=
              dirichletEnergy_affine V₁ w₁ (1 - t)⁻¹ (-(1 - t)⁻¹ * t) f
            have hcs : C₁ ≤ dirichletEnergy V₁ w₁ g₁ :=
              csInf_le (capSet_bddBelow V₁ w₁ hw₁ a z) ⟨g₁, hg₁a, hg₁z, rfl⟩
            rw [hE1] at hcs
            have hsqpos : 0 < (1 - t) ^ 2 := sq_pos_of_ne_zero hd
            have := mul_le_mul_of_nonneg_left hcs hsqpos.le
            have hsimp : (1 - t) ^ 2 * (((1 - t)⁻¹) ^ 2 * dirichletEnergy V₁ w₁ f) =
                dirichletEnergy V₁ w₁ f := by field_simp
            linarith
        have hb2 : t ^ 2 * C₂ ≤ dirichletEnergy V₂ w₂ f := by
          by_cases ht0 : t = 0
          · simp [ht0, dirichletEnergy_nonneg V₂ w₂ hw₂ f]
          · let g₂ : α → ℝ := fun u => t⁻¹ * f u + 0
            have hg₂z : g₂ z = 1 := by simp [g₂, t, ht0]
            have hg₂b : g₂ b = 0 := by simp [g₂, hfb]
            have hE2 : dirichletEnergy V₂ w₂ g₂ = (t⁻¹) ^ 2 * dirichletEnergy V₂ w₂ f :=
              dirichletEnergy_affine V₂ w₂ t⁻¹ 0 f
            have hcs : C₂ ≤ dirichletEnergy V₂ w₂ g₂ :=
              csInf_le (capSet_bddBelow V₂ w₂ hw₂ z b) ⟨g₂, hg₂z, hg₂b, rfl⟩
            rw [hE2] at hcs
            have hsqpos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
            have := mul_le_mul_of_nonneg_left hcs hsqpos.le
            have hsimp : t ^ 2 * ((t⁻¹) ^ 2 * dirichletEnergy V₂ w₂ f) =
                dirichletEnergy V₂ w₂ f := by field_simp
            linarith
        have hmin : C₁ * C₂ / (C₁ + C₂) ≤ (1 - t) ^ 2 * C₁ + t ^ 2 * C₂ := by
          rw [div_le_iff₀ hCsum_pos]
          nlinarith [sq_nonneg ((C₁ + C₂) * t - C₁)]
        linarith
    unfold effRes
    classical
    rw [if_neg hab, if_neg haz, if_neg hbz.symm]
    change (sInf (capSet (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) a b))⁻¹ = C₁⁻¹ + C₂⁻¹
    rw [hC_eq]
    field_simp
    ring
  by_cases h12 : x ∈ V₁ ∧ y ∈ V₂
  · simp only [h12]
    have hxz : x ≠ z := fun hx_eq => h2 ⟨hx_eq ▸ hz₂, h12.2⟩
    have hyz : y ≠ z := fun hy_eq => h1 ⟨h12.1, hy_eq ▸ hz₁⟩
    exact cross x h12.1 y h12.2 hxz hyz
  · simp only [h12]
    have hx2 : x ∈ V₂ := (Finset.mem_union.mp hx).resolve_left fun hx1 =>
      h12 ⟨hx1, (Finset.mem_union.mp hy).resolve_left fun hy1 => h1 ⟨hx1, hy1⟩⟩
    have hy1 : y ∈ V₁ := (Finset.mem_union.mp hy).resolve_right fun hy2 => h2 ⟨hx2, hy2⟩
    have hxz : x ≠ z := fun hx_eq => h1 ⟨hx_eq ▸ hz₁, hy1⟩
    have hyz : y ≠ z := fun hy_eq => h2 ⟨hx2, hy_eq ▸ hz₂⟩
    rw [effRes_symm]
    exact cross y hy1 x hx2 hyz hxz
