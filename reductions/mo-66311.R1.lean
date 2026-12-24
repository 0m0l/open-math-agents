import OMAStatements.S_mo_66311

/-!
# Reduction of Schur character independence on S_n to fixed-multiset monomial independence
Credit: @minimumnz

We prove unconditionally:
1. Both sharp lower bounds: `n >= k` for homogeneous degree `k` (via `cycleType` conjugacy
   invariance and strict partition count `p(n) < p(k)`), and `n >= 2k` for degrees `<= k`
   (via the hook Jacobi-Trudi identity `I_d(sigma) = h_d(sigma) + sum (-1)^j (s_{(d-2j+1,1^{j-1})}(sigma) + s_{(d-2j,1^j)}(sigma))`
   and complementation `I_k(sigma) = I_{n-k}(sigma)` on `sigma`-invariant subsets).
2. Jacobi-Trudi unitriangularity under base-`(k + 1)` partition rank, reducing
   linear independence of Schur characters at `n = k` and `n = 2k` to linear independence
   of the fixed-multiset monomial characters `H1` (at `n = k`) and `H2` (at `n = 2k`).
-/

namespace OMA.R_mo_66311_R1

def H1 : Prop :=
  ∀ k : ℕ, LinearIndependent ℂ
    (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin k)) =>
      (shape.parts.map (fun d : ℕ =>
        (((Finset.univ : Finset (Sym (Fin k) d)).filter
          (fun s => Sym.map σ s = s)).card : ℂ))).prod)

def H2 : Prop :=
  ∀ k : ℕ, LinearIndependent ℂ
    (fun (shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin (2 * k))) =>
      (shape.2.parts.map (fun d : ℕ =>
        (((Finset.univ : Finset (Sym (Fin (2 * k)) d)).filter
          (fun s => Sym.map σ s = s)).card : ℂ))).prod)

section Helpers

open scoped BigOperators
open OMA.S_mo_66311

lemma linearIndependent_of_upper_unitriangular
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rk : ι → ℕ) (v w : ι → V) (c : ι → ι → ℂ)
    (hdiag : ∀ i, c i i = 1)
    (htri : ∀ i j, i ≠ j → c i j ≠ 0 → rk i < rk j)
    (hv : ∀ i, v i = ∑ j, c i j • w j)
    (hli : LinearIndependent ℂ w) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i_goal
  by_contra hne
  have hne' : (Finset.univ.filter (fun i => g i ≠ 0)).Nonempty :=
    ⟨i_goal, Finset.mem_filter.mpr ⟨Finset.mem_univ i_goal, hne⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun i => g i ≠ 0)) rk hne'
  have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hsum : ∑ j, (∑ i, g i * c i j) • w j = 0 := by
    calc ∑ j, (∑ i, g i * c i j) • w j
      _ = ∑ i, g i • ∑ j, c i j • w j := by
          simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ i, g i • v i := by simp_rw [← hv]
      _ = 0 := hg
  have hcoeff := hli (fun j => ∑ i, g i * c i j) hsum i₀
  have hcoeff_eq : (∑ i, g i * c i i₀) = g i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp [hdiag i₀]
    · intro i _ hii₀
      by_cases hgi : g i = 0
      · simp [hgi]
      · have hle : rk i₀ ≤ rk i := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)
        have hcz : c i i₀ = 0 := by
          by_contra hnz
          exact absurd (htri i i₀ hii₀ hnz) (not_lt.mpr hle)
        simp [hcz]
    · simp
  exact hgi₀ (hcoeff_eq ▸ hcoeff)

lemma multiset_card_le_sum_of_pos (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a t)
    have ht : t.card ≤ t.sum := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    omega

private def wtRank (k : ℕ) (shape : Nat.Partition k) : ℕ :=
  ∑ w ∈ Finset.Icc 1 k, (k + 1) ^ w * Multiset.countP (w ≤ ·) shape.parts

lemma countP_le_card_parts {k : ℕ} (shape : Nat.Partition k) (w : ℕ) :
    Multiset.countP (w ≤ ·) shape.parts ≤ k := by
  calc Multiset.countP (w ≤ ·) shape.parts
    _ ≤ shape.parts.card := Multiset.countP_le_card _ _
    _ ≤ shape.parts.sum := multiset_card_le_sum_of_pos shape.parts (fun _ hx => shape.parts_pos hx)
    _ = k := shape.parts_sum

lemma geom_base_bound (k v : ℕ) (hv : 1 ≤ v) :
    ∑ w ∈ Finset.Ico 1 v, (k + 1) ^ w * k < (k + 1) ^ v := by
  induction v with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hv with h1 | hm
    · have hm0 : m = 0 := by omega
      subst hm0
      simp
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Ico_succ_top hm1]
      have ih' := ih hm1
      calc (∑ w ∈ Finset.Ico 1 m, (k + 1) ^ w * k) + (k + 1) ^ m * k
        _ < (k + 1) ^ m + (k + 1) ^ m * k := Nat.add_lt_add_right ih' _
        _ = (k + 1) ^ (m + 1) := by ring

lemma wtRank_lt_of_countP_gt {k : ℕ} (s₁ s₂ : Nat.Partition k) (v : ℕ)
    (hv1 : 1 ≤ v) (hvk : v ≤ k)
    (hgt : Multiset.countP (v ≤ ·) s₁.parts < Multiset.countP (v ≤ ·) s₂.parts)
    (hge : ∀ w, v < w → w ≤ k →
      Multiset.countP (w ≤ ·) s₁.parts ≤ Multiset.countP (w ≤ ·) s₂.parts) :
    wtRank k s₁ < wtRank k s₂ := by
  unfold wtRank
  have hsplit : Finset.Icc 1 k =
      Finset.Ico 1 v ∪ ({v} ∪ Finset.Ioc v k) := by
    ext w; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_singleton, Finset.mem_Ioc]; omega
  have hdisj1 : Disjoint (Finset.Ico 1 v) ({v} ∪ Finset.Ioc v k) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at hw1 hw2
    omega
  have hdisj2 : Disjoint ({v} : Finset ℕ) (Finset.Ioc v k) := by
    simp [Finset.mem_Ioc]
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  simp only [Finset.sum_singleton]
  have hlow : ∑ w ∈ Finset.Ico 1 v, (k + 1) ^ w * Multiset.countP (w ≤ ·) s₁.parts < (k + 1) ^ v := by
    calc ∑ w ∈ Finset.Ico 1 v, (k + 1) ^ w * Multiset.countP (w ≤ ·) s₁.parts
      _ ≤ ∑ w ∈ Finset.Ico 1 v, (k + 1) ^ w * k := by
          apply Finset.sum_le_sum
          intro w _
          exact Nat.mul_le_mul_left _ (countP_le_card_parts s₁ w)
      _ < (k + 1) ^ v := geom_base_bound k v hv1
  have hmid : (k + 1) ^ v * Multiset.countP (v ≤ ·) s₁.parts + (k + 1) ^ v ≤
      (k + 1) ^ v * Multiset.countP (v ≤ ·) s₂.parts := by
    have : Multiset.countP (v ≤ ·) s₁.parts + 1 ≤ Multiset.countP (v ≤ ·) s₂.parts := hgt
    calc (k + 1) ^ v * Multiset.countP (v ≤ ·) s₁.parts + (k + 1) ^ v
      _ = (k + 1) ^ v * (Multiset.countP (v ≤ ·) s₁.parts + 1) := by ring
      _ ≤ (k + 1) ^ v * Multiset.countP (v ≤ ·) s₂.parts := Nat.mul_le_mul_left _ this
  have hhigh : ∑ w ∈ Finset.Ioc v k, (k + 1) ^ w * Multiset.countP (w ≤ ·) s₁.parts ≤
      ∑ w ∈ Finset.Ioc v k, (k + 1) ^ w * Multiset.countP (w ≤ ·) s₂.parts := by
    apply Finset.sum_le_sum
    intro w hw
    rw [Finset.mem_Ioc] at hw
    exact Nat.mul_le_mul_left _ (hge w hw.1 hw.2)
  omega

lemma symmetricPowerCharacter_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symmetricPowerCharacter σ 0 = 1 := by
  unfold symmetricPowerCharacter
  simp only [lt_irrefl, ↓reduceIte, Int.toNat_zero]
  have hflt : ((Finset.univ : Finset (Sym (Fin n) 0)).filter (fun s => Sym.map σ s = s)) =
      Finset.univ := by
    ext s
    simp [Subsingleton.elim (Sym.map σ s) s]
  rw [hflt]
  simp

lemma symmetricPowerCharacter_neg {n : ℕ} (σ : Equiv.Perm (Fin n)) {d : ℤ} (hd : d < 0) :
    symmetricPowerCharacter σ d = 0 := by
  unfold symmetricPowerCharacter
  simp [hd]

lemma symmetricPowerCharacter_conj {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (d : ℤ) :
    symmetricPowerCharacter (τ * σ * τ⁻¹) d = symmetricPowerCharacter σ d := by
  unfold symmetricPowerCharacter
  split_ifs with hd
  · rfl
  · congr 1
    let τi : Equiv.Perm (Fin n) := τ⁻¹
    apply Finset.card_bij (fun s _ => Sym.map τi s)
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      calc Sym.map σ (Sym.map τi s)
        _ = Sym.map (fun x => σ (τi x)) s := Sym.map_map _ _ _
        _ = Sym.map (fun x => τi ((τ * σ * τ⁻¹) x)) s := by
            congr 1; ext x; simp [τi, Equiv.Perm.mul_apply]
        _ = Sym.map τi (Sym.map (τ * σ * τ⁻¹) s) := (Sym.map_map _ _ _).symm
        _ = Sym.map τi s := by rw [hs.2]
    · intro s₁ _ s₂ _ heq
      calc s₁ = Sym.map (fun x => τ (τi x)) s₁ := by
            have : (fun x => τ (τi x)) = id := by ext x; simp [τi]
            rw [this]; exact (Sym.map_id' s₁).symm
        _ = Sym.map τ (Sym.map τi s₁) := (Sym.map_map _ _ _).symm
        _ = Sym.map τ (Sym.map τi s₂) := by rw [heq]
        _ = Sym.map (fun x => τ (τi x)) s₂ := Sym.map_map _ _ _
        _ = s₂ := by
            have : (fun x => τ (τi x)) = id := by ext x; simp [τi]
            rw [this]; exact Sym.map_id' s₂
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨Sym.map τ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · calc Sym.map (τ * σ * τ⁻¹) (Sym.map τ s)
          _ = Sym.map (fun x => (τ * σ * τ⁻¹) (τ x)) s := Sym.map_map _ _ _
          _ = Sym.map (fun x => τ (σ x)) s := by
              congr 1; ext x; simp [Equiv.Perm.mul_apply]
          _ = Sym.map τ (Sym.map σ s) := (Sym.map_map _ _ _).symm
          _ = Sym.map τ s := by rw [hs.2]
      · calc Sym.map τi (Sym.map τ s)
          _ = Sym.map (fun x => τi (τ x)) s := Sym.map_map _ _ _
          _ = s := by
              have : (fun x => τi (τ x)) = id := by ext x; simp [τi]
              rw [this]; exact Sym.map_id' s

lemma schurCharacter_conj {k n : ℕ} (shape : Nat.Partition k) (τ σ : Equiv.Perm (Fin n)) :
    schurCharacter shape (τ * σ * τ⁻¹) = schurCharacter shape σ := by
  unfold schurCharacter
  simp only [symmetricPowerCharacter_conj]

-- Cycle partition of a permutation in Perm (Fin n)
private def cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.support.card) 1
  parts_pos := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · have := Equiv.Perm.two_le_of_mem_cycleType hx; omega
    · rw [Multiset.mem_replicate] at hx; omega
  parts_sum := by
    rw [Multiset.sum_add, Equiv.Perm.sum_cycleType, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hle : σ.support.card ≤ n := by
      calc σ.support.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    omega

lemma cyclePartition_eq_imp_isConj {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : cyclePartition σ = cyclePartition τ) : IsConj σ τ := by
  rw [Equiv.Perm.isConj_iff_cycleType_eq]
  have hp : (cyclePartition σ).parts.filter (2 ≤ ·) = (cyclePartition τ).parts.filter (2 ≤ ·) := by
    rw [h]
  have hflt : ∀ ρ : Equiv.Perm (Fin n), (cyclePartition ρ).parts.filter (2 ≤ ·) = ρ.cycleType := by
    intro ρ
    unfold cyclePartition
    rw [Multiset.filter_add]
    have h1 : ρ.cycleType.filter (2 ≤ ·) = ρ.cycleType :=
      Multiset.filter_eq_self.mpr (fun _ hx => Equiv.Perm.two_le_of_mem_cycleType hx)
    have h2 : (Multiset.replicate (n - ρ.support.card) 1).filter (2 ≤ ·) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro a ha
      rw [Multiset.mem_replicate] at ha
      omega
    rw [h1, h2, add_zero]
  rwa [hflt σ, hflt τ] at hp

lemma schurCharacter_eq_of_cyclePartition_eq {k n : ℕ} (shape : Nat.Partition k)
    {σ τ : Equiv.Perm (Fin n)} (h : cyclePartition σ = cyclePartition τ) :
    schurCharacter shape σ = schurCharacter shape τ := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp (cyclePartition_eq_imp_isConj h).symm
  exact schurCharacter_conj shape u τ

-- Strict inequality `card (Nat.Partition n) < card (Nat.Partition k)` for `1 ≤ n < k`
lemma card_partition_lt {n k : ℕ} (hn : 1 ≤ n) (hnk : n < k) :
    Fintype.card (Nat.Partition n) < Fintype.card (Nat.Partition k) := by
  let pad : Nat.Partition n → Nat.Partition k := fun p =>
    { parts := p.parts + Multiset.replicate (k - n) 1
      parts_pos := by
        intro x hx
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact p.parts_pos hx
        · rw [Multiset.mem_replicate] at hx; omega
      parts_sum := by
        rw [Multiset.sum_add, p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  have hinj : Function.Injective pad := by
    intro p₁ p₂ hp
    ext1
    have hp' : p₁.parts + Multiset.replicate (k - n) 1 =
        p₂.parts + Multiset.replicate (k - n) 1 := congrArg Nat.Partition.parts hp
    exact add_right_cancel hp'
  let singleK : Nat.Partition k :=
    { parts := {k}
      parts_pos := by intro x hx; simp at hx; omega
      parts_sum := by simp }
  have hnotmem : singleK ∉ Set.range pad := by
    rintro ⟨p, hp⟩
    have h1 : (1 : ℕ) ∈ (pad p).parts := by
      dsimp [pad]
      rw [Multiset.mem_add]
      right
      rw [Multiset.mem_replicate]
      exact ⟨by omega, rfl⟩
    rw [hp] at h1
    change 1 ∈ ({k} : Multiset ℕ) at h1
    simp at h1
    omega
  have hsub : Finset.univ.image pad ⊂ (Finset.univ : Finset (Nat.Partition k)) := by
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    refine ⟨singleK, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    rintro ⟨p, _, hp⟩
    exact hnotmem ⟨p, hp⟩
  calc Fintype.card (Nat.Partition n)
    _ = (Finset.univ : Finset (Nat.Partition n)).card := rfl
    _ = (Finset.univ.image pad).card := (Finset.card_image_of_injective _ hinj).symm
    _ < (Finset.univ : Finset (Nat.Partition k)).card := Finset.card_lt_card hsub
    _ = Fintype.card (Nat.Partition k) := rfl

lemma schurCharacter_fin_zero {k : ℕ} (hk : 1 ≤ k) (shape : Nat.Partition k)
    (σ : Equiv.Perm (Fin 0)) : schurCharacter shape σ = 0 := by
  unfold schurCharacter
  set rows := shape.parts.sort (· ≥ ·)
  have hlen : 0 < rows.length := by
    rw [Multiset.length_sort]
    by_contra h0
    have hcard : shape.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := shape.parts_sum
    rw [hcard] at hsum; simp at hsum; omega
  let i0 : Fin rows.length := ⟨0, hlen⟩
  apply Matrix.det_eq_zero_of_row_eq_zero i0
  intro j
  simp only [Matrix.of_apply]
  have hr0_mem : rows[0] ∈ shape.parts := by
    rw [← Multiset.mem_sort (· ≥ ·)]
    exact List.getElem_mem hlen
  have hr0_pos : 0 < rows[0] := shape.parts_pos hr0_mem
  have hget : rows.get i0 = rows[0] := rfl
  rw [hget]
  unfold symmetricPowerCharacter
  have hdeg_pos : ¬ ((rows[0] : ℤ) - (i0.val : ℤ) + (j.val : ℤ) < 0) := by
    change ¬ ((rows[0] : ℤ) - 0 + (j.val : ℤ) < 0); omega
  rw [if_neg hdeg_pos]
  have hd_pos : 0 < ((rows[0] : ℤ) - (i0.val : ℤ) + (j.val : ℤ)).toNat := by
    change 0 < ((rows[0] : ℤ) - 0 + (j.val : ℤ)).toNat; omega
  have hempty : IsEmpty (Sym (Fin 0) ((rows[0] : ℤ) - (i0.val : ℤ) + (j.val : ℤ)).toNat) := by
    refine ⟨fun s => ?_⟩
    have hne : s.1 ≠ 0 := by intro h; have := s.2; rw [h] at this; simp at this; omega
    obtain ⟨x, _⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Fin.elim0 x
  have hfilter_empty : ((Finset.univ : Finset (Sym (Fin 0) ((rows[0] : ℤ) - (i0.val : ℤ) + (j.val : ℤ)).toNat)).filter
      (fun s => Sym.map σ s = s)) = ∅ := by
    ext s; exact (hempty.false s).elim
  rw [hfilter_empty]
  rfl

lemma not_linearIndependent_homog_lt {k n : ℕ} (hnk : n < k) :
    ¬ LinearIndependent ℂ
      (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape σ : ℂ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · intro hli
    let singleK : Nat.Partition k :=
      { parts := {k}
        parts_pos := by intro x hx; simp at hx; omega
        parts_sum := by simp }
    have h0 : (fun σ : Equiv.Perm (Fin 0) => (schurCharacter singleK σ : ℂ)) = 0 := by
      ext σ
      simp [schurCharacter_fin_zero (by omega) singleK σ]
    exact hli.ne_zero singleK h0
  · intro hli
    -- Map `Equiv.Perm (Fin n) → ℂ` lies inside the subspace of functions constant on `cyclePartition` fibers!
    let pull : (Nat.Partition n → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ) :=
      { toFun := fun f σ => f (cyclePartition σ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Every `schurCharacter shape` factors through `pull`?! Wait: only on images of `cyclePartition`!
    -- Even better: for each `p : Nat.Partition n`, if `∃ σ, cyclePartition σ = p` pick `Classical.choose` value, else `0`!
    classical
    let g : Nat.Partition k → (Nat.Partition n → ℂ) := fun shape p =>
      if h : ∃ σ : Equiv.Perm (Fin n), cyclePartition σ = p then
        (schurCharacter shape (Classical.choose h) : ℂ)
      else 0
    have hfactor : (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape σ : ℂ)) = fun shape => pull (g shape) := by
      ext shape σ
      dsimp [pull, g]
      have hex : ∃ τ : Equiv.Perm (Fin n), cyclePartition τ = cyclePartition σ := ⟨σ, rfl⟩
      rw [dif_pos hex]
      exact mod_cast (schurCharacter_eq_of_cyclePartition_eq shape (Classical.choose_spec hex)).symm
    rw [hfactor] at hli
    have hli_g : LinearIndependent ℂ g := LinearIndependent.of_comp pull hli
    have hcard := hli_g.fintype_card_le_finrank
    rw [Module.finrank_pi] at hcard
    have hlt := card_partition_lt hn_pos hnk
    omega

-- Module 2: Jacobi-Trudi unitriangularity
private def hProd {k n : ℕ} (shape : Nat.Partition k) (σ : Equiv.Perm (Fin n)) : ℂ :=
  (shape.parts.map (fun d : ℕ =>
    (((Finset.univ : Finset (Sym (Fin n) d)).filter
      (fun s => Sym.map σ s = s)).card : ℂ))).prod

lemma list_coe_eq_univ_map_get {α : Type*} (l : List α) :
    (↑l : Multiset α) = (Finset.univ : Finset (Fin l.length)).val.map l.get := by
  have h1 : (Finset.univ : Finset (Fin l.length)).val = ↑(List.finRange l.length) := by
    ext i
    simp
  rw [h1, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

lemma multiset_countP_univ_map {α β : Type*} [Fintype α] (f : α → β) (p : β → Prop) [DecidablePred p] :
    Multiset.countP p ((Finset.univ : Finset α).val.map f) =
      (Finset.univ.filter (fun i : α => p (f i))).card := by
  rw [Multiset.countP_map]
  rfl

lemma jt_perm_partition {k : ℕ} (shape : Nat.Partition k)
    (π : Equiv.Perm (Fin (shape.parts.sort (· ≥ ·)).length))
    (hnonneg : ∀ i : Fin (shape.parts.sort (· ≥ ·)).length,
      0 ≤ ((shape.parts.sort (· ≥ ·)).get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)) :
    ∃ μ : Nat.Partition k,
      μ.parts = (((Finset.univ : Finset (Fin (shape.parts.sort (· ≥ ·)).length)).val.map
        (fun i => (((shape.parts.sort (· ≥ ·)).get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat)).filter
        (0 < ·)) := by
  let rows := shape.parts.sort (· ≥ ·)
  let L := rows.length
  let d : Fin L → ℕ := fun i =>
    ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat
  have hd_sum_z : (∑ i : Fin L, (d i : ℤ)) = (k : ℤ) := by
    have hd_eq : ∀ i : Fin L, (d i : ℤ) = (rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ) :=
      fun i => Int.toNat_of_nonneg (hnonneg i)
    simp_rw [hd_eq]
    have hperm_sum : (∑ i : Fin L, ((π i).val : ℤ)) = ∑ i : Fin L, (i.val : ℤ) :=
      Equiv.Perm.sum_comp π Finset.univ (fun j : Fin L => (j.val : ℤ)) (by simp)
    have hrows_sum : (∑ i : Fin L, rows.get i) = k := by
      have hc : ((Finset.univ : Finset (Fin L)).val.map rows.get).sum = ∑ i : Fin L, rows.get i := rfl
      rw [← hc, ← list_coe_eq_univ_map_get rows, Multiset.sort_eq, shape.parts_sum]
    have hrows_sum_z : (∑ i : Fin L, (rows.get i : ℤ)) = (k : ℤ) := by exact_mod_cast hrows_sum
    calc ∑ i : Fin L, ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ))
      _ = (∑ i : Fin L, (rows.get i : ℤ)) - (∑ i : Fin L, (i.val : ℤ)) +
            (∑ i : Fin L, ((π i).val : ℤ)) := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (k : ℤ) := by rw [hperm_sum, hrows_sum_z]; ring
  have hd_sum : ((Finset.univ : Finset (Fin L)).val.map d).sum = k := by
    change (∑ i : Fin L, d i) = k
    exact_mod_cast hd_sum_z
  let ms : Multiset ℕ := ((Finset.univ : Finset (Fin L)).val.map d).filter (0 < ·)
  have hms_sum : ms.sum = k := by
    have hsplit := Multiset.filter_add_not (0 < ·) ((Finset.univ : Finset (Fin L)).val.map d)
    have hzero : (((Finset.univ : Finset (Fin L)).val.map d).filter (fun x => ¬ 0 < x)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      rw [Multiset.mem_filter] at hx
      omega
    have := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, hzero, add_zero, hd_sum] at this
    exact this
  exact ⟨{ parts := ms
           parts_pos := fun {x} hx => (Multiset.mem_filter.mp hx).2
           parts_sum := hms_sum }, rfl⟩

lemma jt_wtRank_strict {k : ℕ} (shape : Nat.Partition k)
    (π : Equiv.Perm (Fin (shape.parts.sort (· ≥ ·)).length))
    (hπ : π ≠ 1)
    (hnonneg : ∀ i : Fin (shape.parts.sort (· ≥ ·)).length,
      0 ≤ ((shape.parts.sort (· ≥ ·)).get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ))
    (μ : Nat.Partition k)
    (hμ : μ.parts = (((Finset.univ : Finset (Fin (shape.parts.sort (· ≥ ·)).length)).val.map
      (fun i => (((shape.parts.sort (· ≥ ·)).get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat)).filter
      (0 < ·))) :
    wtRank k shape < wtRank k μ := by
  let rows := shape.parts.sort (· ≥ ·)
  let L := rows.length
  let d : Fin L → ℕ := fun i => ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat
  have hne_set : (Finset.univ.filter (fun i : Fin L => π i ≠ i)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hπ
    ext i
    by_contra hi
    have hi' : π i ≠ i := fun h => hi (congrArg Fin.val h)
    have : i ∈ (∅ : Finset (Fin L)) := hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩
    simp at this
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun i : Fin L => π i ≠ i)) Fin.val hne_set
  have hπ_ne : π i₀ ≠ i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hfix_lt : ∀ j : Fin L, j.val < i₀.val → π j = j := by
    intro j hj
    by_contra hj_ne
    have := hi₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩)
    omega
  have hπ_gt : i₀.val < (π i₀).val := by
    rcases lt_trichotomy (π i₀).val i₀.val with hlt | heq | hgt
    · have hfix := hfix_lt (π i₀) hlt
      exact absurd (π.injective hfix) hπ_ne
    · exact absurd (Fin.ext heq) hπ_ne
    · exact hgt
  let v : ℕ := rows.get i₀ + 1
  have hv1 : 1 ≤ v := by omega
  have hdi₀ : v ≤ d i₀ := by
    dsimp [v, d]
    have hnn := hnonneg i₀
    omega
  have hdi₀_mem : d i₀ ∈ μ.parts := by
    rw [hμ, Multiset.mem_filter]
    refine ⟨Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩, by omega⟩
  have hvk : v ≤ k := by
    have hdle : d i₀ ≤ μ.parts.sum := Multiset.le_sum_of_mem hdi₀_mem
    rw [μ.parts_sum] at hdle
    omega
  have hsorted : rows.Pairwise (· ≥ ·) := Multiset.pairwise_sort shape.parts (· ≥ ·)
  have hrows_ge : ∀ j : Fin L, i₀.val ≤ j.val → rows.get j ≤ rows.get i₀ := by
    intro j hj
    rcases eq_or_lt_of_le hj with heq | hlt
    · have : j = i₀ := Fin.ext heq.symm
      rw [this]
    · exact (List.pairwise_iff_get.mp hsorted) i₀ j hlt
  have hcount_shape : ∀ w : ℕ, v ≤ w →
      Multiset.countP (w ≤ ·) shape.parts =
        (Finset.univ.filter (fun j : Fin L => j.val < i₀.val ∧ w ≤ rows.get j)).card := by
    intro w hw
    have hsort_eq : shape.parts = (Finset.univ : Finset (Fin L)).val.map rows.get := by
      rw [← Multiset.sort_eq shape.parts (· ≥ ·)]
      exact list_coe_eq_univ_map_get rows
    rw [hsort_eq, multiset_countP_univ_map]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hjw
      refine ⟨?_, hjw⟩
      by_contra hge
      have hr := hrows_ge j (by omega)
      omega
    · exact And.right
  have hcount_μ : ∀ w : ℕ, v ≤ w →
      Multiset.countP (w ≤ ·) μ.parts =
        (Finset.univ.filter (fun j : Fin L => w ≤ d j)).card := by
    intro w hw
    rw [hμ, Multiset.countP_filter, multiset_countP_univ_map]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (w ≤ d j ∧ 0 < d j) ↔ w ≤ d j
    omega
  have hsub_le : ∀ w : ℕ, v ≤ w →
      Finset.univ.filter (fun j : Fin L => j.val < i₀.val ∧ w ≤ rows.get j) ⊆
        Finset.univ.filter (fun j : Fin L => w ≤ d j) := by
    intro w hw j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    have hpj := hfix_lt j hj.2.1
    have hdj : d j = rows.get j := by
      dsimp [d]
      rw [hpj]
      omega
    rw [hdj]
    exact hj.2.2
  apply wtRank_lt_of_countP_gt shape μ v hv1 hvk
  · rw [hcount_shape v (le_refl v), hcount_μ v (le_refl v)]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (hsub_le v (le_refl v))]
    refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hdi₀⟩, ?_⟩
    simp
  · intro w hvw _
    rw [hcount_shape w (by omega), hcount_μ w (by omega)]
    exact Finset.card_le_card (hsub_le w (by omega))

lemma jtDet_unitriangular {k n : ℕ} (shape : Nat.Partition k) :
    ∃ c : Nat.Partition k → ℂ,
      c shape = 1 ∧
      (∀ μ, shape ≠ μ → c μ ≠ 0 → wtRank k shape < wtRank k μ) ∧
      (∀ σ : Equiv.Perm (Fin n),
        (schurCharacter shape σ : ℂ) = ∑ μ : Nat.Partition k, c μ * hProd μ σ) := by
  classical
  let rows := shape.parts.sort (· ≥ ·)
  let L := rows.length
  let valid (π : Equiv.Perm (Fin L)) : Prop :=
    ∀ i : Fin L, 0 ≤ (rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)
  let partOf (π : Equiv.Perm (Fin L)) (h : valid π) : Nat.Partition k :=
    Classical.choose (jt_perm_partition shape π h)
  have hpartOf (π : Equiv.Perm (Fin L)) (h : valid π) :
      (partOf π h).parts = (((Finset.univ : Finset (Fin L)).val.map
        (fun i => ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat)).filter (0 < ·)) :=
    Classical.choose_spec (jt_perm_partition shape π h)
  have hpart_one : ∀ h1 : valid 1, partOf 1 h1 = shape := by
    intro h1
    ext1
    rw [hpartOf 1 h1]
    have hfun : (fun i : Fin L => ((rows.get i : ℤ) - (i.val : ℤ) + (((1 : Equiv.Perm (Fin L)) i).val : ℤ)).toNat) =
        rows.get := by
      ext i; simp
    rw [hfun, ← list_coe_eq_univ_map_get rows, Multiset.sort_eq]
    exact Multiset.filter_eq_self.mpr (fun _ hx => shape.parts_pos hx)
  let c : Nat.Partition k → ℂ := fun μ =>
    ∑ π ∈ Finset.univ.attach,
      if h : valid π.1 then
        if partOf π.1 h = μ then (Equiv.Perm.sign π.1 : ℤ) else 0
      else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · -- `c shape = 1`
    dsimp [c]
    rw [Finset.sum_eq_single ⟨1, Finset.mem_univ 1⟩]
    · have hv1 : valid 1 := by intro i; simp
      rw [dif_pos hv1, if_pos (hpart_one hv1)]
      simp
    · rintro ⟨π, _⟩ _ hne
      have hπ1 : π ≠ 1 := fun h => hne (Subtype.ext h)
      split_ifs with hv hp
      · exfalso
        have hlt := jt_wtRank_strict shape π hπ1 hv (partOf π hv) (hpartOf π hv)
        rw [hp] at hlt
        exact lt_irrefl _ hlt
      · rfl
      · rfl
    · simp
  · -- `shape ≠ μ → c μ ≠ 0 → wtRank k shape < wtRank k μ`
    intro μ hne hcz
    dsimp [c] at hcz
    obtain ⟨⟨π, _⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcz
    split_ifs at hterm with hv hp
    · have hπ1 : π ≠ 1 := by
        rintro rfl
        exact hne (hpart_one hv ▸ hp)
      rw [← hp]
      exact jt_wtRank_strict shape π hπ1 hv (partOf π hv) (hpartOf π hv)
    · contradiction
    · contradiction
  · -- `schurCharacter shape σ = ∑ μ, c μ * hProd μ σ`
    intro σ
    dsimp [c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold schurCharacter
    change ((Matrix.of fun (i j : Fin L) =>
      symmetricPowerCharacter σ ((rows.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det : ℂ) = _
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    push_cast
    rw [← Finset.sum_attach Finset.univ]
    apply Finset.sum_congr rfl
    rintro ⟨π, _⟩ _
    by_cases hv : valid π
    · simp_rw [dif_pos hv, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ (partOf π hv)]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      -- Show `∏ i, symmetricPowerCharacter σ (...) = hProd (partOf π hv) σ`
      unfold hProd
      rw [hpartOf π hv]
      let d : Fin L → ℕ := fun i => ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat
      let f : ℕ → ℂ := fun m => (((Finset.univ : Finset (Sym (Fin n) m)).filter (fun s => Sym.map σ s = s)).card : ℂ)
      have hlhs : (∏ i : Fin L, (symmetricPowerCharacter σ ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)) : ℂ)) =
          ∏ i : Fin L, f (d i) := by
        apply Finset.prod_congr rfl
        intro i _
        have hnn := hv i
        unfold symmetricPowerCharacter
        rw [if_neg (by omega)]
        rfl
      rw [hlhs]
      have hf0 : f 0 = 1 := by
        have := symmetricPowerCharacter_zero σ
        unfold symmetricPowerCharacter at this
        simp only [lt_irrefl, ↓reduceIte, Int.toNat_zero] at this
        dsimp [f]
        exact_mod_cast this
      have hsplit := Multiset.filter_add_not (0 < ·) ((Finset.univ : Finset (Fin L)).val.map d)
      have hprod_all : (((Finset.univ : Finset (Fin L)).val.map d).map f).prod = ∏ i : Fin L, f (d i) := by
        rw [Multiset.map_map]
        rfl
      conv_lhs => rw [← hprod_all, ← hsplit, Multiset.map_add, Multiset.prod_add]
      have hprod_zero : ((((Finset.univ : Finset (Fin L)).val.map d).filter (fun x => ¬ 0 < x)).map f).prod = 1 := by
        apply Multiset.prod_eq_one
        intro z hz
        rw [Multiset.mem_map] at hz
        rcases hz with ⟨x, hx, rfl⟩
        rw [Multiset.mem_filter] at hx
        have hx0 : x = 0 := by omega
        rw [hx0, hf0]
      rw [hprod_zero, mul_one]
    · simp_rw [dif_neg hv, zero_mul, Finset.sum_const_zero]
      dsimp [valid] at hv
      push Not at hv
      rcases hv with ⟨i₀, hi₀⟩
      have hz : (symmetricPowerCharacter σ ((rows.get i₀ : ℤ) - (i₀.val : ℤ) + ((π i₀).val : ℤ)) : ℂ) = 0 := by
        exact_mod_cast symmetricPowerCharacter_neg σ hi₀
      have hprod0 : (∏ i : Fin L, (symmetricPowerCharacter σ ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hz
      simpa using hprod0

-- Module 3A: Hook Jacobi-Trudi recurrence and elementary symmetric character recurrence
private def elemDet (h : ℤ → ℤ) (j : ℕ) : ℤ :=
  (Matrix.of fun (a b : Fin j) => h (1 - (a.val : ℤ) + (b.val : ℤ))).det

private def hookMat (h : ℤ → ℤ) (r s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ :=
  Matrix.of fun (a b : Fin (s + 1)) =>
    if a.val = 0 then h ((r : ℤ) + (b.val : ℤ))
    else h (1 - (a.val : ℤ) + (b.val : ℤ))

lemma hookMat_zero_det (h : ℤ → ℤ) (r : ℕ) :
    (hookMat h r 0).det = h r := by
  unfold hookMat
  simp [Matrix.det_unique]

lemma hookMat_one_eq_elemDet (h : ℤ → ℤ) (s : ℕ) :
    (hookMat h 1 s).det = elemDet h (s + 1) := by
  unfold hookMat elemDet
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  split_ifs with ha
  · rw [ha]; ring_nf
  · rfl

lemma hookMat_succ_det (h : ℤ → ℤ) (h0 : h 0 = 1) (hneg : ∀ z : ℤ, z < 0 → h z = 0)
    (r s : ℕ) :
    (hookMat h r (s + 1)).det = h r * elemDet h (s + 1) - (hookMat h (r + 1) s).det := by
  rw [Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin s,
      (-1 : ℤ) ^ (i.succ.succ : ℕ) * hookMat h r (s + 1) i.succ.succ 0 *
        ((hookMat h r (s + 1)).submatrix i.succ.succ.succAbove Fin.succ).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hval : hookMat h r (s + 1) i.succ.succ 0 = 0 := by
      unfold hookMat
      simp only [Matrix.of_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Fin.val_zero]
      apply hneg
      omega
    rw [hval]
    ring
  rw [hrest, add_zero]
  have he0 : hookMat h r (s + 1) 0 0 = h r := by
    unfold hookMat; simp
  have he1 : hookMat h r (s + 1) 1 0 = 1 := by
    unfold hookMat
    change (if (1 : ℕ) = 0 then h ((r : ℤ) + 0) else h (1 - 1 + 0)) = 1
    simp [h0]
  have hsub0 : (hookMat h r (s + 1)).submatrix (0 : Fin (s + 2)).succAbove Fin.succ =
      Matrix.of (fun a b : Fin (s + 1) => h (1 - (a.val : ℤ) + (b.val : ℤ))) := by
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hookMat, Matrix.of_apply, Fin.val_succ]
    rw [if_neg (Nat.succ_ne_zero a.val)]
    congr 1; omega
  have hsub1 : (hookMat h r (s + 1)).submatrix (1 : Fin (s + 2)).succAbove Fin.succ =
      hookMat h (r + 1) s := by
    ext a b
    simp only [Matrix.submatrix_apply, hookMat, Matrix.of_apply]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · have hsa : (1 : Fin (s + 2)).succAbove 0 = 0 := by
        ext; simp [Fin.succAbove]
      rw [hsa]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ]
      congr 1; omega
    · have hsa : ((1 : Fin (s + 2)).succAbove a'.succ).val = a'.val + 2 := by
        simp [Fin.succAbove]
      rw [hsa, Fin.val_succ, if_neg (by omega), Fin.val_succ, if_neg (by omega)]
      congr 1; omega
  have h1eq : (Fin.succ (0 : Fin (s + 1))) = (1 : Fin (s + 2)) := rfl
  rw [h1eq, he0, he1, hsub0, hsub1]
  have h0val : ((0 : Fin (s + 2)) : ℕ) = 0 := rfl
  have h1val : ((1 : Fin (s + 2)) : ℕ) = 1 := rfl
  rw [h0val, h1val]
  unfold elemDet
  ring

lemma elemDet_zero (h : ℤ → ℤ) : elemDet h 0 = 1 := by
  unfold elemDet; simp

lemma elemDet_rec (h : ℤ → ℤ) (h0 : h 0 = 1) (hneg : ∀ z : ℤ, z < 0 → h z = 0)
    (d : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * elemDet h j * h ((d : ℤ) - (j : ℤ)) = 0 := by
  have hexp : ∀ s r : ℕ,
      (hookMat h r s).det =
        ∑ q ∈ Finset.range (s + 1), (-1 : ℤ) ^ q * h ((r : ℤ) + (q : ℤ)) * elemDet h (s - q) := by
    intro s
    induction s with
    | zero =>
      intro r
      rw [hookMat_zero_det]
      simp [elemDet_zero]
    | succ s ih =>
      intro r
      rw [hookMat_succ_det h h0 hneg r s, ih (r + 1), Finset.sum_range_succ' _ (s + 1)]
      simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, Nat.sub_zero]
      have hsum_eq :
          ∑ k ∈ Finset.range (s + 1),
            (-1 : ℤ) ^ (k + 1) * h ((r : ℤ) + ((k + 1 : ℕ) : ℤ)) * elemDet h (s + 1 - (k + 1)) =
          -(∑ q ∈ Finset.range (s + 1),
            (-1 : ℤ) ^ q * h (((r + 1 : ℕ) : ℤ) + (q : ℤ)) * elemDet h (s - q)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Nat.succ_sub_succ_eq_sub]
        have harg : (r : ℤ) + ((k + 1 : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) + (k : ℤ) := by omega
        rw [harg, pow_succ]
        ring
      rw [hsum_eq]
      ring
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h1 := hexp s 1
  rw [hookMat_one_eq_elemDet] at h1
  simp only [Nat.cast_one] at h1
  rw [Finset.sum_range_succ]
  have hs_cast : ((Nat.succ s : ℕ) : ℤ) = (s : ℤ) + 1 := by omega
  simp_rw [hs_cast]
  rw [sub_self, h0, mul_one]
  have hrefl : ∑ j ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ j * elemDet h j * h (((s : ℤ) + 1) - (j : ℤ)) =
      ∑ q ∈ Finset.range (s + 1),
        (-1 : ℤ) ^ (s - q) * elemDet h (s - q) * h ((1 : ℤ) + (q : ℤ)) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_range] at hq
    have hsub : s + 1 - 1 - q = s - q := by omega
    rw [hsub]
    have hcast : ((s : ℤ) + 1) - ((s - q : ℕ) : ℤ) = (1 : ℤ) + (q : ℤ) := by omega
    rw [hcast]
  rw [hrefl]
  have hsign : ∑ q ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ (s - q) * elemDet h (s - q) * h ((1 : ℤ) + (q : ℤ)) =
      (-1 : ℤ) ^ s * ∑ q ∈ Finset.range (s + 1),
        (-1 : ℤ) ^ q * h ((1 : ℤ) + (q : ℤ)) * elemDet h (s - q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_range] at hq
    have hp : (-1 : ℤ) ^ s * (-1 : ℤ) ^ q = (-1 : ℤ) ^ (s - q) := by
      have hsq : (-1 : ℤ) ^ (2 * q) = 1 := by simp [pow_mul]
      calc (-1 : ℤ) ^ s * (-1 : ℤ) ^ q
        _ = (-1 : ℤ) ^ (s - q + 2 * q) := by
            rw [← pow_add]; congr 1; omega
        _ = (-1 : ℤ) ^ (s - q) * (-1 : ℤ) ^ (2 * q) := pow_add _ _ _
        _ = (-1 : ℤ) ^ (s - q) := by rw [hsq, mul_one]
    calc (-1 : ℤ) ^ (s - q) * elemDet h (s - q) * h ((1 : ℤ) + (q : ℤ))
      _ = ((-1 : ℤ) ^ s * (-1 : ℤ) ^ q) * h ((1 : ℤ) + (q : ℤ)) * elemDet h (s - q) := by
          rw [hp]; ring
      _ = (-1 : ℤ) ^ s * ((-1 : ℤ) ^ q * h ((1 : ℤ) + (q : ℤ)) * elemDet h (s - q)) := by ring
  rw [hsign, ← h1]
  have hcancel : (-1 : ℤ) ^ s + (-1 : ℤ) ^ (s + 1) = 0 := by
    rw [pow_succ]; ring
  calc (-1 : ℤ) ^ s * elemDet h (s + 1) + (-1 : ℤ) ^ (s + 1) * elemDet h (s + 1)
    _ = ((-1 : ℤ) ^ s + (-1 : ℤ) ^ (s + 1)) * elemDet h (s + 1) := by ring
    _ = 0 := by rw [hcancel, zero_mul]

lemma perm_eq_of_pairwise_ge : ∀ {l₁ l₂ : List ℕ},
    l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: l₂, hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l₁, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l₁, b :: l₂, hp, h1, h2 => by
    have hab : a = b := by
      have ha_mem : a ∈ b :: l₂ := hp.subset (List.mem_cons_self)
      have hb_mem : b ∈ a :: l₁ := hp.symm.subset (List.mem_cons_self)
      have hab1 : b ≥ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · exact le_refl _
        · exact (List.pairwise_cons.mp h2).1 a ha'
      have hab2 : a ≥ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb'
        · exact le_refl _
        · exact (List.pairwise_cons.mp h1).1 b hb'
      omega
    subst hab
    congr 1
    exact perm_eq_of_pairwise_ge (List.Perm.cons_inv hp)
      (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

private def hookPartition (r s : ℕ) (hr : 1 ≤ r) : Nat.Partition (r + s) where
  parts := r ::ₘ Multiset.replicate s 1
  parts_pos := by
    intro x hx
    rw [Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · rw [Multiset.mem_replicate] at hx; omega
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]

private def onePartition (j : ℕ) : Nat.Partition j where
  parts := Multiset.replicate j 1
  parts_pos := by intro x hx; rw [Multiset.mem_replicate] at hx; omega
  parts_sum := by rw [Multiset.sum_replicate, smul_eq_mul, mul_one]

lemma hookPartition_sort (r s : ℕ) (hr : 1 ≤ r) :
    (hookPartition r s hr).parts.sort (· ≥ ·) = r :: List.replicate s 1 := by
  apply perm_eq_of_pairwise_ge
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rfl
  · exact Multiset.pairwise_sort _ (· ≥ ·)
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro x hx; rw [List.mem_replicate] at hx; omega
    · induction s with
      | zero => simp
      | succ s ih =>
        rw [List.replicate_succ, List.pairwise_cons]
        exact ⟨fun x hx => by rw [List.mem_replicate] at hx; omega, ih⟩

lemma onePartition_sort (j : ℕ) :
    (onePartition j).parts.sort (· ≥ ·) = List.replicate j 1 := by
  apply perm_eq_of_pairwise_ge
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rfl
  · exact Multiset.pairwise_sort _ (· ≥ ·)
  · induction j with
    | zero => simp
    | succ j ih =>
      rw [List.replicate_succ, List.pairwise_cons]
      exact ⟨fun x hx => by rw [List.mem_replicate] at hx; omega, ih⟩

lemma hookPartition_schur {n : ℕ} (r s : ℕ) (hr : 1 ≤ r) (σ : Equiv.Perm (Fin n)) :
    schurCharacter (hookPartition r s hr) σ = (hookMat (symmetricPowerCharacter σ) r s).det := by
  unfold schurCharacter
  set rows := (hookPartition r s hr).parts.sort (· ≥ ·)
  have hrows : rows = r :: List.replicate s 1 := hookPartition_sort r s hr
  have hlen : rows.length = s + 1 := by rw [hrows]; simp
  let e : Fin rows.length ≃ Fin (s + 1) := (Fin.castOrderIso hlen).toEquiv
  rw [← Matrix.det_reindex_self e]
  apply congrArg Matrix.det
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, hookMat]
  have ha_val : (e.symm a).val = a.val := rfl
  have hb_val : (e.symm b).val = b.val := rfl
  have hget : rows.get (e.symm a) = (r :: List.replicate s 1)[a.val] := by
    change rows[(e.symm a).val] = _
    simp only [hrows, ha_val]
  rw [hget, ha_val, hb_val]
  rcases a with ⟨_ | a', ha_lt⟩
  · simp
  · simp [List.getElem_cons_succ]

lemma onePartition_schur {n : ℕ} (j : ℕ) (σ : Equiv.Perm (Fin n)) :
    schurCharacter (onePartition j) σ = elemDet (symmetricPowerCharacter σ) j := by
  unfold schurCharacter elemDet
  set rows := (onePartition j).parts.sort (· ≥ ·)
  have hrows : rows = List.replicate j 1 := onePartition_sort j
  have hlen : rows.length = j := by rw [hrows]; simp
  let e : Fin rows.length ≃ Fin j := (Fin.castOrderIso hlen).toEquiv
  rw [← Matrix.det_reindex_self e]
  apply congrArg Matrix.det
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  have ha_val : (e.symm a).val = a.val := rfl
  have hb_val : (e.symm b).val = b.val := rfl
  have hget : rows.get (e.symm a) = (List.replicate j 1)[a.val] := by
    change rows[(e.symm a).val] = _
    simp only [hrows, ha_val]
  rw [hget, ha_val, hb_val, List.getElem_replicate]
  norm_num

-- Module 3B: Orbit recurrences and invariant subset identity
private def hGen {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (d : ℤ) : ℤ :=
  if d < 0 then 0
  else ((Finset.univ : Finset (Sym α d.toNat)).filter (fun s => Sym.map σ s = s)).card

private def invSub {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (d : ℤ) : ℤ :=
  if d < 0 then 0
  else ((Finset.univ : Finset (Finset α)).filter
    (fun S => S.card = d.toNat ∧ S.image σ = S)).card

lemma hGen_zero {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    hGen σ 0 = 1 := by
  unfold hGen
  simp only [lt_irrefl, ↓reduceIte, Int.toNat_zero]
  have hflt : ((Finset.univ : Finset (Sym α 0)).filter (fun s => Sym.map σ s = s)) = Finset.univ := by
    ext s; simp [Subsingleton.elim (Sym.map σ s) s]
  rw [hflt]; simp

lemma hGen_neg {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) {d : ℤ} (hd : d < 0) :
    hGen σ d = 0 := by
  unfold hGen; simp [hd]

lemma invSub_zero {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    invSub σ 0 = 1 := by
  unfold invSub
  simp only [lt_irrefl, ↓reduceIte, Int.toNat_zero]
  have hflt : ((Finset.univ : Finset (Finset α)).filter (fun S => S.card = 0 ∧ S.image σ = S)) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => by subst h; simp⟩
  rw [hflt]; simp

lemma invSub_neg {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) {d : ℤ} (hd : d < 0) :
    invSub σ d = 0 := by
  unfold invSub; simp [hd]

lemma count_const_on_sameCycle {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    {m : ℕ} (s : Sym α m) (hs : Sym.map σ s = s) {x y : α}
    (hxy : Equiv.Perm.SameCycle σ x y) :
    Multiset.count y s.1 = Multiset.count x s.1 := by
  have hstep : ∀ z : α, Multiset.count (σ z) s.1 = Multiset.count z s.1 := by
    intro z
    have hval : Multiset.map σ s.1 = s.1 := congrArg Subtype.val hs
    conv_lhs => rw [← hval]
    exact Multiset.count_map_eq_count' σ s.1 σ.injective z
  have hnat : ∀ n : ℕ, ∀ z : α, Multiset.count (((σ ^ n) : Equiv.Perm α) z) s.1 = Multiset.count z s.1 := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  rcases hxy with ⟨k, rfl⟩
  cases k with
  | ofNat n =>
    simpa using hnat n x
  | negSucc n =>
    have h1 := hnat (n + 1) (((σ ^ Int.negSucc n) : Equiv.Perm α) x)
    have hcancel : ((σ ^ (n + 1) : Equiv.Perm α) (((σ ^ Int.negSucc n) : Equiv.Perm α) x)) = x := by
      change (((σ ^ ((n + 1 : ℕ) : ℤ)) * (σ ^ Int.negSucc n)) x) = x
      rw [← zpow_add]
      have hz : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
      rw [hz, zpow_zero, Equiv.Perm.one_apply]
    rw [hcancel] at h1
    exact h1.symm

lemma mem_const_on_sameCycle {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    (S : Finset α) (hS : S.image σ = S) {x y : α}
    (hxy : Equiv.Perm.SameCycle σ x y) :
    y ∈ S ↔ x ∈ S := by
  have hstep : ∀ z : α, σ z ∈ S ↔ z ∈ S := by
    intro z
    conv_lhs => rw [← hS]
    exact σ.injective.mem_finset_image
  have hnat : ∀ n : ℕ, ∀ z : α, ((σ ^ n : Equiv.Perm α) z) ∈ S ↔ z ∈ S := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  rcases hxy with ⟨k, rfl⟩
  cases k with
  | ofNat n => simpa using hnat n x
  | negSucc n =>
    have h1 := hnat (n + 1) (((σ ^ Int.negSucc n) : Equiv.Perm α) x)
    have hcancel : ((σ ^ (n + 1) : Equiv.Perm α) (((σ ^ Int.negSucc n) : Equiv.Perm α) x)) = x := by
      change (((σ ^ ((n + 1 : ℕ) : ℤ)) * (σ ^ Int.negSucc n)) x) = x
      rw [← zpow_add]
      have hz : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
      rw [hz, zpow_zero, Equiv.Perm.one_apply]
    rw [hcancel] at h1
    exact h1.symm

private def orbitFinset {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ : α) : Finset α :=
  Finset.univ.filter (fun x => Equiv.Perm.SameCycle σ x₀ x)

lemma mem_orbitFinset_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ x : α) :
    x ∈ orbitFinset σ x₀ ↔ Equiv.Perm.SameCycle σ x₀ x := by
  simp [orbitFinset]

lemma orbitFinset_apply_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ x : α) :
    σ x ∈ orbitFinset σ x₀ ↔ x ∈ orbitFinset σ x₀ := by
  simp only [mem_orbitFinset_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    calc ((σ ^ (k - 1) : Equiv.Perm α) x₀)
      _ = (σ⁻¹ : Equiv.Perm α) ((σ ^ k : Equiv.Perm α) x₀) := by
          change ((σ ^ (k - 1)) x₀) = (σ⁻¹ * (σ ^ k)) x₀
          rw [← zpow_neg_one, ← zpow_add]
          congr 2; omega
      _ = (σ⁻¹ : Equiv.Perm α) (σ x) := by rw [hk]
      _ = x := by simp
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    calc ((σ ^ (k + 1) : Equiv.Perm α) x₀)
      _ = σ ((σ ^ k : Equiv.Perm α) x₀) := by
          change ((σ ^ (k + 1)) x₀) = (σ ^ (1 : ℤ) * (σ ^ k)) x₀
          rw [← zpow_add]
          congr 2; omega
      _ = σ x := by rw [hk]

lemma orbitFinset_image {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ : α) :
    (orbitFinset σ x₀).image σ = orbitFinset σ x₀ := by
  ext y
  constructor
  · rw [Finset.mem_image]
    rintro ⟨x, hx, rfl⟩
    exact (orbitFinset_apply_iff σ x₀ x).mpr hx
  · intro hy
    rw [Finset.mem_image]
    refine ⟨(σ⁻¹ : Equiv.Perm α) y, ?_, by simp⟩
    rw [← orbitFinset_apply_iff σ x₀]
    simpa using hy

private def complPerm {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ : α) :
    Equiv.Perm {x : α // x ∉ orbitFinset σ x₀} where
  toFun x := ⟨σ x.1, fun h => x.2 ((orbitFinset_apply_iff σ x₀ x.1).mp h)⟩
  invFun x := ⟨(σ⁻¹ : Equiv.Perm α) x.1, fun h =>
    x.2 (by have := (orbitFinset_apply_iff σ x₀ ((σ⁻¹ : Equiv.Perm α) x.1)).mpr h; simpa using this)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

lemma hGen_orbit_rec {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ : α) (d : ℤ) :
    hGen σ d = hGen σ (d - ((orbitFinset σ x₀).card : ℤ)) + hGen (complPerm σ x₀) d := by
  let C := orbitFinset σ x₀
  let r := C.card
  have hx₀C : x₀ ∈ C := (mem_orbitFinset_iff σ x₀ x₀).mpr (Equiv.Perm.SameCycle.refl σ x₀)
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨x₀, hx₀C⟩
  have hC_map : Multiset.map σ C.val = C.val := by
    have himg := congrArg Finset.val (orbitFinset_image σ x₀)
    rwa [Finset.image_val_of_injOn σ.injective.injOn] at himg
  by_cases hd : d < 0
  · rw [hGen_neg σ hd, hGen_neg σ (by omega), hGen_neg (complPerm σ x₀) hd, add_zero]
  · push Not at hd
    let m := d.toNat
    have hm_eq : (m : ℤ) = d := Int.toNat_of_nonneg hd
    have hsplit_card :
        (((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).filter (fun s => x₀ ∈ s.1)).card +
        (((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).filter (fun s => ¬ x₀ ∈ s.1)).card =
        ((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).card :=
      Finset.card_filter_add_card_filter_not _
    -- Part 1: `x₀ ∈ s.1`
    have hle_of_in : ∀ s : Sym α m, Sym.map σ s = s → x₀ ∈ s.1 → C.val ≤ s.1 := by
      intro s hs_fix hx₀_in
      rw [Multiset.le_iff_count]
      intro y
      by_cases hy : y ∈ C
      · rw [Multiset.count_eq_one_of_mem C.nodup hy]
        rw [count_const_on_sameCycle σ s hs_fix ((mem_orbitFinset_iff σ x₀ y).mp hy)]
        exact Multiset.count_pos.mpr hx₀_in
      · rw [Multiset.count_eq_zero.mpr hy]; omega
    have hpart1 : (((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).filter
        (fun s => x₀ ∈ s.1)).card = hGen σ (d - (r : ℤ)) := by
      by_cases hmr : m < r
      · rw [hGen_neg σ (by omega)]
        have hemp : (((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).filter
            (fun s => x₀ ∈ s.1)) = ∅ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hs_fix, hx₀_in⟩
          have hcard_le := Multiset.card_le_card (hle_of_in s hs_fix hx₀_in)
          have hs_card : s.1.card = m := s.2
          change r ≤ s.1.card at hcard_le
          omega
        rw [hemp]; rfl
      · push Not at hmr
        unfold hGen
        rw [if_neg (by omega)]
        have htoNat : (d - (r : ℤ)).toNat = m - r := by omega
        rw [htoNat]
        norm_cast
        apply Finset.card_bij (fun s hs =>
          Sym.mk (s.1 - C.val) (by
            rw [Finset.mem_filter, Finset.mem_filter] at hs
            rw [Multiset.card_sub (hle_of_in s hs.1.2 hs.2), s.2]
            rfl))
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_filter] at hs
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext1
          change Multiset.map σ (s.1 - C.val) = s.1 - C.val
          have hle := hle_of_in s hs.1.2 hs.2
          have hadd : Multiset.map σ (s.1 - C.val) + C.val = (s.1 - C.val) + C.val := by
            calc Multiset.map σ (s.1 - C.val) + C.val
              _ = Multiset.map σ (s.1 - C.val) + Multiset.map σ C.val := by rw [hC_map]
              _ = Multiset.map σ (s.1 - C.val + C.val) := (Multiset.map_add σ _ _).symm
              _ = Multiset.map σ s.1 := by rw [tsub_add_cancel_of_le hle]
              _ = s.1 := congrArg Subtype.val hs.1.2
              _ = (s.1 - C.val) + C.val := (tsub_add_cancel_of_le hle).symm
          exact add_right_cancel hadd
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_filter, Finset.mem_filter] at hs₁ hs₂
          have hle₁ := hle_of_in s₁ hs₁.1.2 hs₁.2
          have hle₂ := hle_of_in s₂ hs₂.1.2 hs₂.2
          have heq_val : s₁.1 - C.val = s₂.1 - C.val := congrArg Subtype.val heq
          ext1
          calc s₁.1 = (s₁.1 - C.val) + C.val := (tsub_add_cancel_of_le hle₁).symm
            _ = (s₂.1 - C.val) + C.val := by rw [heq_val]
            _ = s₂.1 := tsub_add_cancel_of_le hle₂
        · intro (t : Sym α (m - r)) ht
          rw [Finset.mem_filter] at ht
          let s_new : Sym α m := Sym.mk (t.1 + C.val) (by rw [Multiset.card_add, t.2]; change m - r + r = m; omega)
          refine ⟨s_new, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · ext1
              change Multiset.map σ (t.1 + C.val) = t.1 + C.val
              rw [Multiset.map_add, show Multiset.map σ t.1 = t.1 from congrArg Subtype.val ht.2, hC_map]
            · change x₀ ∈ t.1 + C.val
              rw [Multiset.mem_add]; right; exact hx₀C
          · ext1
            change (t.1 + C.val) - C.val = t.1
            exact add_tsub_cancel_right t.1 C.val
    -- Part 2: `x₀ ∉ s.1`
    have hpart2 : (((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).filter
        (fun s => ¬ x₀ ∈ s.1)).card = ((Finset.univ : Finset (Sym {x : α // x ∉ C} m)).filter
          (fun t => Sym.map (complPerm σ x₀) t = t)).card := by
      symm
      apply Finset.card_bij (fun t _ => Sym.map Subtype.val t)
      · intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · calc Sym.map σ (Sym.map Subtype.val t)
            _ = Sym.map (fun x : {x : α // x ∉ C} => σ x.1) t := Sym.map_map _ _ _
            _ = Sym.map (fun x : {x : α // x ∉ C} => ((complPerm σ x₀ x).1)) t := rfl
            _ = Sym.map Subtype.val (Sym.map (complPerm σ x₀) t) := (Sym.map_map _ _ _).symm
            _ = Sym.map Subtype.val t := by rw [ht.2]
        · change ¬ x₀ ∈ Multiset.map Subtype.val t.1
          rw [Multiset.mem_map]
          rintro ⟨y, _, hy⟩
          have hyC : y.1 ∈ C := by simpa [hy] using hx₀C
          exact y.2 hyC
      · intro t₁ _ t₂ _ heq
        ext1
        exact Multiset.map_injective Subtype.val_injective (congrArg Subtype.val heq)
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_filter] at hs
        have hall_notC : ∀ y ∈ s.1, y ∉ C := by
          intro y hy hyC
          have hc0 : Multiset.count x₀ s.1 = 0 := Multiset.count_eq_zero.mpr hs.2
          have hcy := count_const_on_sameCycle σ s hs.1.2 ((mem_orbitFinset_iff σ x₀ y).mp hyC)
          have hpos := Multiset.count_pos.mpr hy
          omega
        let ms' : Multiset {x : α // x ∉ C} :=
          s.1.attach.map (fun y => ⟨y.1, hall_notC y.1 y.2⟩)
        have hmap_ms' : ms'.map Subtype.val = s.1 := by
          simp [ms']
        let t : Sym {x : α // x ∉ C} m := ⟨ms', by
          have := congrArg Multiset.card hmap_ms'
          rw [Multiset.card_map, s.2] at this
          exact this⟩
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext1
          apply Multiset.map_injective Subtype.val_injective
          change (t.1.map (complPerm σ x₀)).map Subtype.val = t.1.map Subtype.val
          rw [Multiset.map_map]
          have hcomp : (Subtype.val ∘ complPerm σ x₀) = (σ ∘ Subtype.val) := rfl
          rw [hcomp, ← Multiset.map_map, hmap_ms']
          exact congrArg Subtype.val hs.1.2
        · ext1
          exact hmap_ms'
    unfold hGen
    rw [if_neg (by omega : ¬ d < 0), if_neg (by omega : ¬ d < 0)]
    have hsplit_z : (((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).card : ℤ) =
        ((((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).filter (fun s => x₀ ∈ s.1)).card : ℤ) +
        ((((Finset.univ : Finset (Sym α m)).filter (fun s => Sym.map σ s = s)).filter (fun s => ¬ x₀ ∈ s.1)).card : ℤ) := by
      exact_mod_cast hsplit_card.symm
    rw [hsplit_z, hpart1]
    congr 1
    exact_mod_cast hpart2

lemma invSub_orbit_rec {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ : α) (d : ℤ) :
    invSub σ d = invSub (complPerm σ x₀) d + invSub (complPerm σ x₀) (d - ((orbitFinset σ x₀).card : ℤ)) := by
  let C := orbitFinset σ x₀
  let r := C.card
  have hx₀C : x₀ ∈ C := (mem_orbitFinset_iff σ x₀ x₀).mpr (Equiv.Perm.SameCycle.refl σ x₀)
  have hC_img : C.image σ = C := orbitFinset_image σ x₀
  by_cases hd : d < 0
  · rw [invSub_neg σ hd, invSub_neg (complPerm σ x₀) hd, invSub_neg (complPerm σ x₀) (by omega), add_zero]
  · push Not at hd
    let m := d.toNat
    have hm_eq : (m : ℤ) = d := Int.toNat_of_nonneg hd
    have hsplit_card :
        (((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).filter (fun S => x₀ ∈ S)).card +
        (((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).filter (fun S => ¬ x₀ ∈ S)).card =
        ((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).card :=
      Finset.card_filter_add_card_filter_not _
    let emb : {x : α // x ∉ C} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    -- Part 1 (`x₀ ∉ S`): bijects with `invSub (complPerm σ x₀) d`
    have hpart_out : (((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).filter
        (fun S => ¬ x₀ ∈ S)).card =
        ((Finset.univ : Finset (Finset {x : α // x ∉ C})).filter
          (fun T => T.card = m ∧ T.image (complPerm σ x₀) = T)).card := by
      symm
      apply Finset.card_bij (fun T _ => T.map emb)
      · intro T hT
        rw [Finset.mem_filter] at hT
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [Finset.card_map]; exact hT.2.1
        · ext y
          simp only [Finset.mem_image, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            refine ⟨complPerm σ x₀ z, ?_, rfl⟩
            rw [← hT.2.2]
            exact Finset.mem_image_of_mem _ hz
          · rintro ⟨z, hz, rfl⟩
            rw [← hT.2.2, Finset.mem_image] at hz
            rcases hz with ⟨w, hw, rfl⟩
            exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
        · simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
          rintro ⟨z, _, hz⟩
          exact z.2 (hz ▸ hx₀C)
      · intro T₁ _ T₂ _ heq
        ext z
        have := Finset.ext_iff.mp heq z.1
        simpa [emb] using this
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_filter] at hS
        have hdisj : ∀ y ∈ S, y ∉ C := by
          intro y hyS hyC
          have := (mem_const_on_sameCycle σ S hS.1.2.2 ((mem_orbitFinset_iff σ x₀ y).mp hyC)).mp hyS
          exact hS.2 this
        let T : Finset {x : α // x ∉ C} := Finset.univ.filter (fun z => z.1 ∈ S)
        have hmap_T : T.map emb = S := by
          ext y
          simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ hz, fun hy => ⟨⟨y, hdisj y hy⟩, hy, rfl⟩⟩
        refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hmap_T⟩
        · have := congrArg Finset.card hmap_T
          rwa [Finset.card_map, hS.1.2.1] at this
        · ext z
          simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w, hw, rfl⟩
            change σ w.1 ∈ S
            rw [← hS.1.2.2]
            exact Finset.mem_image_of_mem _ hw
          · intro hz
            refine ⟨(complPerm σ x₀)⁻¹ z, ?_, by simp⟩
            change (σ⁻¹ : Equiv.Perm α) z.1 ∈ S
            have hmem : σ ((σ⁻¹ : Equiv.Perm α) z.1) ∈ S := by simpa using hz
            rw [← hS.1.2.2] at hmem
            exact σ.injective.mem_finset_image.mp hmem
    -- Part 2 (`x₀ ∈ S`): bijects with `invSub (complPerm σ x₀) (d - r)`
    have hpart_in : (((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).filter
        (fun S => x₀ ∈ S)).card = invSub (complPerm σ x₀) (d - (r : ℤ)) := by
      by_cases hmr : m < r
      · rw [invSub_neg _ (by omega)]
        have hemp : (((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).filter
            (fun S => x₀ ∈ S)) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hcard, himg⟩, hx₀S⟩
          have hsub : C ⊆ S := fun y hy =>
            (mem_const_on_sameCycle σ S himg ((mem_orbitFinset_iff σ x₀ y).mp hy)).mpr hx₀S
          have := Finset.card_le_card hsub
          change r ≤ S.card at this
          omega
        rw [hemp]; rfl
      · push Not at hmr
        unfold invSub
        rw [if_neg (by omega)]
        have htoNat : (d - (r : ℤ)).toNat = m - r := by omega
        rw [htoNat]
        norm_cast
        symm
        apply Finset.card_bij (fun T _ => T.map emb ∪ C)
        · intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.mem_filter, Finset.mem_filter]
          have hdisj : Disjoint (T.map emb) C := by
            rw [Finset.disjoint_left]
            intro y hy
            simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hy
            rcases hy with ⟨z, _, rfl⟩
            exact z.2
          refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_union_right _ hx₀C⟩
          · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hT.2.1]
            change m - r + r = m; omega
          · rw [Finset.image_union, hC_img]
            congr 1
            ext y
            simp only [Finset.mem_image, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
              refine ⟨complPerm σ x₀ z, ?_, rfl⟩
              rw [← hT.2.2]
              exact Finset.mem_image_of_mem _ hz
            · rintro ⟨z, hz, rfl⟩
              rw [← hT.2.2, Finset.mem_image] at hz
              rcases hz with ⟨w, hw, rfl⟩
              exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
        · intro T₁ _ T₂ _ heq
          ext z
          have h := Finset.ext_iff.mp heq z.1
          simp only [Finset.mem_union, Finset.mem_map, emb, Function.Embedding.coeFn_mk] at h
          constructor
          · intro hz
            rcases h.mp (Or.inl ⟨z, hz, rfl⟩) with ⟨w, hw, hwz⟩ | hzC
            · rwa [Subtype.ext hwz] at hw
            · exact (z.2 hzC).elim
          · intro hz
            rcases h.mpr (Or.inl ⟨z, hz, rfl⟩) with ⟨w, hw, hwz⟩ | hzC
            · rwa [Subtype.ext hwz] at hw
            · exact (z.2 hzC).elim
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_filter] at hS
          have hsub : C ⊆ S := fun y hy =>
            (mem_const_on_sameCycle σ S hS.1.2.2 ((mem_orbitFinset_iff σ x₀ y).mp hy)).mpr hS.2
          let T : Finset {x : α // x ∉ C} := Finset.univ.filter (fun z => z.1 ∈ S)
          have hmap_T : T.map emb ∪ C = S := by
            ext y
            simp only [T, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, emb, Function.Embedding.coeFn_mk]
            constructor
            · rintro (⟨z, hz, rfl⟩ | hyC)
              · exact hz
              · exact hsub hyC
            · intro hyS
              by_cases hyC : y ∈ C
              · exact Or.inr hyC
              · exact Or.inl ⟨⟨y, hyC⟩, hyS, rfl⟩
          have hdisj : Disjoint (T.map emb) C := by
            rw [Finset.disjoint_left]
            intro y hy
            simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hy
            rcases hy with ⟨z, _, rfl⟩
            exact z.2
          refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hmap_T⟩
          · have hcard_eq := congrArg Finset.card hmap_T
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hS.1.2.1] at hcard_eq
            change T.card + r = m at hcard_eq
            omega
          · ext z
            simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨w, hw, rfl⟩
              change σ w.1 ∈ S
              rw [← hS.1.2.2]
              exact Finset.mem_image_of_mem _ hw
            · intro hz
              refine ⟨(complPerm σ x₀)⁻¹ z, ?_, by simp⟩
              change (σ⁻¹ : Equiv.Perm α) z.1 ∈ S
              have hmem : σ ((σ⁻¹ : Equiv.Perm α) z.1) ∈ S := by simpa using hz
              rw [← hS.1.2.2] at hmem
              exact σ.injective.mem_finset_image.mp hmem
    unfold invSub
    rw [if_neg (by omega : ¬ d < 0), if_neg (by omega : ¬ d < 0)]
    have hsplit_z : (((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).card : ℤ) =
        ((((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).filter (fun S => ¬ x₀ ∈ S)).card : ℤ) +
        ((((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ S.image σ = S)).filter (fun S => x₀ ∈ S)).card : ℤ) := by
      have := hsplit_card.symm
      omega
    rw [hsplit_z, hpart_in]
    congr 1
    exact_mod_cast hpart_out

lemma elemDet_unique (h : ℤ → ℤ) (h0 : h 0 = 1) (hneg : ∀ z : ℤ, z < 0 → h z = 0)
    (A : ℕ → ℤ) (hA0 : A 0 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.range (m + 1), A j * h ((m : ℤ) - (j : ℤ)) = 0) :
    ∀ j : ℕ, A j = (-1 : ℤ) ^ j * elemDet h j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hA0, elemDet_zero]
    · have h1 := hrec j hj
      have h2 := elemDet_rec h h0 hneg j hj
      rw [Finset.sum_range_succ] at h1 h2
      rw [sub_self, h0, mul_one] at h1 h2
      have hsum_eq : ∑ x ∈ Finset.range j, A x * h ((j : ℤ) - (x : ℤ)) =
          ∑ x ∈ Finset.range j, (-1 : ℤ) ^ x * elemDet h x * h ((j : ℤ) - (x : ℤ)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [ih x (Finset.mem_range.mp hx)]
      linarith

lemma elemDet_orbit_rec {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ : α) (j : ℕ) :
    (-1 : ℤ) ^ j * elemDet (hGen σ) j =
      (-1 : ℤ) ^ j * elemDet (hGen (complPerm σ x₀)) j -
        (if (orbitFinset σ x₀).card ≤ j then
          (-1 : ℤ) ^ (j - (orbitFinset σ x₀).card) * elemDet (hGen (complPerm σ x₀)) (j - (orbitFinset σ x₀).card)
        else 0) := by
  let r := (orbitFinset σ x₀).card
  have hx₀C : x₀ ∈ orbitFinset σ x₀ := (mem_orbitFinset_iff σ x₀ x₀).mpr (Equiv.Perm.SameCycle.refl σ x₀)
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨x₀, hx₀C⟩
  let A : ℕ → ℤ := fun q =>
    (-1 : ℤ) ^ q * elemDet (hGen (complPerm σ x₀)) q -
      (if r ≤ q then (-1 : ℤ) ^ (q - r) * elemDet (hGen (complPerm σ x₀)) (q - r) else 0)
  suffices h_eq : ∀ q : ℕ, A q = (-1 : ℤ) ^ q * elemDet (hGen σ) q from (h_eq j).symm
  apply elemDet_unique (hGen σ) (hGen_zero σ) (fun _ hz => hGen_neg σ hz) A
  · dsimp [A]
    rw [if_neg (by omega), elemDet_zero]
    ring
  · intro m hm
    dsimp [A]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ q ∈ Finset.range (m + 1),
        (if r ≤ q then (-1 : ℤ) ^ (q - r) * elemDet (hGen (complPerm σ x₀)) (q - r) else 0) *
          hGen σ ((m : ℤ) - (q : ℤ)) =
        ∑ q ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ q * elemDet (hGen (complPerm σ x₀)) q *
            hGen σ ((m : ℤ) - (q : ℤ) - (r : ℤ)) := by
      by_cases hrm : r ≤ m
      · have hsplit1 : Finset.range (m + 1) = Finset.range r ∪ Finset.Ico r (m + 1) := by
          ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj1 : Disjoint (Finset.range r) (Finset.Ico r (m + 1)) := by
          rw [Finset.disjoint_left]; intro q h1 h2; simp at h1 h2; omega
        conv_lhs => rw [hsplit1, Finset.sum_union hdisj1]
        have hz1 : ∑ q ∈ Finset.range r,
            (if r ≤ q then (-1 : ℤ) ^ (q - r) * elemDet (hGen (complPerm σ x₀)) (q - r) else 0) *
              hGen σ ((m : ℤ) - (q : ℤ)) = 0 := by
          apply Finset.sum_eq_zero; intro q hq; rw [Finset.mem_range] at hq
          rw [if_neg (by omega), zero_mul]
        rw [hz1, zero_add]
        have hbij : ∑ q ∈ Finset.Ico r (m + 1),
            (if r ≤ q then (-1 : ℤ) ^ (q - r) * elemDet (hGen (complPerm σ x₀)) (q - r) else 0) *
              hGen σ ((m : ℤ) - (q : ℤ)) =
            ∑ p ∈ Finset.range (m + 1 - r),
              (-1 : ℤ) ^ p * elemDet (hGen (complPerm σ x₀)) p *
                hGen σ ((m : ℤ) - (p : ℤ) - (r : ℤ)) := by
          apply Finset.sum_bij (fun q _ => q - r)
          · intro q hq; simp only [Finset.mem_Ico] at hq; rw [Finset.mem_range]; omega
          · intro q₁ hq₁ q₂ hq₂ heq; simp only [Finset.mem_Ico] at hq₁ hq₂; omega
          · intro p hp; rw [Finset.mem_range] at hp
            exact ⟨p + r, by simp only [Finset.mem_Ico]; omega, by omega⟩
          · intro q hq; simp only [Finset.mem_Ico] at hq
            rw [if_pos hq.1]
            congr 2; omega
        rw [hbij]
        have hsplit2 : Finset.range (m + 1) = Finset.range (m + 1 - r) ∪ Finset.Ico (m + 1 - r) (m + 1) := by
          ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj2 : Disjoint (Finset.range (m + 1 - r)) (Finset.Ico (m + 1 - r) (m + 1)) := by
          rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
        conv_rhs => rw [hsplit2, Finset.sum_union hdisj2]
        have hz2 : ∑ p ∈ Finset.Ico (m + 1 - r) (m + 1),
            (-1 : ℤ) ^ p * elemDet (hGen (complPerm σ x₀)) p *
              hGen σ ((m : ℤ) - (p : ℤ) - (r : ℤ)) = 0 := by
          apply Finset.sum_eq_zero; intro p hp; simp only [Finset.mem_Ico] at hp
          rw [hGen_neg σ (by omega), mul_zero]
        rw [hz2, add_zero]
      · have hz_lhs : ∑ q ∈ Finset.range (m + 1),
            (if r ≤ q then (-1 : ℤ) ^ (q - r) * elemDet (hGen (complPerm σ x₀)) (q - r) else 0) *
              hGen σ ((m : ℤ) - (q : ℤ)) = 0 := by
          apply Finset.sum_eq_zero; intro q hq; rw [Finset.mem_range] at hq
          rw [if_neg (by omega), zero_mul]
        have hz_rhs : ∑ q ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ q * elemDet (hGen (complPerm σ x₀)) q *
              hGen σ ((m : ℤ) - (q : ℤ) - (r : ℤ)) = 0 := by
          apply Finset.sum_eq_zero; intro q hq; rw [Finset.mem_range] at hq
          rw [hGen_neg σ (by omega), mul_zero]
        rw [hz_lhs, hz_rhs]
    rw [hshift, ← Finset.sum_sub_distrib]
    have hcomb : ∑ q ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ q * elemDet (hGen (complPerm σ x₀)) q * hGen σ ((m : ℤ) - (q : ℤ)) -
         (-1 : ℤ) ^ q * elemDet (hGen (complPerm σ x₀)) q * hGen σ ((m : ℤ) - (q : ℤ) - (r : ℤ))) =
        ∑ q ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ q * elemDet (hGen (complPerm σ x₀)) q *
            hGen (complPerm σ x₀) ((m : ℤ) - (q : ℤ)) := by
      apply Finset.sum_congr rfl
      intro q _
      have horb := hGen_orbit_rec σ x₀ ((m : ℤ) - (q : ℤ))
      change hGen σ ((m : ℤ) - (q : ℤ)) =
        hGen σ ((m : ℤ) - (q : ℤ) - (r : ℤ)) + hGen (complPerm σ x₀) ((m : ℤ) - (q : ℤ)) at horb
      rw [horb]
      ring
    rw [hcomb]
    exact elemDet_rec (hGen (complPerm σ x₀)) (hGen_zero _) (fun _ hz => hGen_neg _ hz) m hm

private def altSumB (h : ℤ → ℤ) (B : ℕ) (d : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (B + 1), (-1 : ℤ) ^ j * elemDet h j * h (d - 2 * (j : ℤ))

lemma altSumB_indep (h : ℤ → ℤ) (hneg : ∀ z : ℤ, z < 0 → h z = 0)
    {B₁ B₂ : ℕ} {d : ℤ} (h1 : d ≤ 2 * (B₁ : ℤ)) (h2 : d ≤ 2 * (B₂ : ℤ)) :
    altSumB h B₁ d = altSumB h B₂ d := by
  have hle : ∀ B M : ℕ, d ≤ 2 * (B : ℤ) → B ≤ M → altSumB h B d = altSumB h M d := by
    intro B M hdB hBM
    unfold altSumB
    have hsplit : Finset.range (M + 1) = Finset.range (B + 1) ∪ Finset.Ico (B + 1) (M + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (B + 1)) (Finset.Ico (B + 1) (M + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hz : ∑ j ∈ Finset.Ico (B + 1) (M + 1), (-1 : ℤ) ^ j * elemDet h j * h (d - 2 * (j : ℤ)) = 0 := by
      apply Finset.sum_eq_zero; intro j hj; simp only [Finset.mem_Ico] at hj
      rw [hneg _ (by omega), mul_zero]
    rw [hz, add_zero]
  exact (hle B₁ (max B₁ B₂) h1 (le_max_left _ _)).trans (hle B₂ (max B₁ B₂) h2 (le_max_right _ _)).symm

lemma invSub_eq_altSumB_aux :
    ∀ (N : ℕ) (α : Type) [Fintype α] [DecidableEq α],
      Fintype.card α = N → ∀ (σ : Equiv.Perm α) (d : ℤ) (B : ℕ),
        d ≤ 2 * (B : ℤ) → invSub σ d = altSumB (hGen σ) B d := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ihN =>
    intro α _ _ hcard σ
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · -- Base case: `IsEmpty α`
      have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      have hh_pos : ∀ m : ℤ, 0 < m → hGen σ m = 0 := by
        intro m hm
        unfold hGen
        rw [if_neg (by omega)]
        have hise : IsEmpty (Sym α m.toNat) := by
          refine ⟨fun s => ?_⟩
          have hne : s.1 ≠ 0 := by intro h; have := s.2; rw [h] at this; simp at this; omega
          obtain ⟨x, _⟩ := Multiset.exists_mem_of_ne_zero hne
          exact hemp.false x
        have hflt : ((Finset.univ : Finset (Sym α m.toNat)).filter (fun s => Sym.map σ s = s)) = ∅ := by
          ext s; exact (hise.false s).elim
        rw [hflt]; rfl
      have helem_pos : ∀ j : ℕ, 1 ≤ j → elemDet (hGen σ) j = 0 := by
        intro j hj
        unfold elemDet
        apply Matrix.det_eq_zero_of_row_eq_zero ⟨0, hj⟩
        intro b
        simp only [Matrix.of_apply]
        exact hh_pos _ (by omega)
      intro d B hdB
      rcases lt_trichotomy d 0 with hlt | rfl | hgt
      · rw [invSub_neg σ hlt]
        unfold altSumB
        symm; apply Finset.sum_eq_zero; intro j _
        rw [hGen_neg σ (by omega), mul_zero]
      · rw [invSub_zero σ]
        unfold altSumB
        rw [Finset.sum_eq_single 0]
        · simp [elemDet_zero, hGen_zero]
        · intro j _ hj0
          rw [hGen_neg σ (by omega), mul_zero]
        · simp
      · have hise : ∀ S : Finset α, S = ∅ := fun S => by ext x; exact (hemp.false x).elim
        unfold invSub
        rw [if_neg (by omega)]
        have hflt : ((Finset.univ : Finset (Finset α)).filter (fun S => S.card = d.toNat ∧ S.image σ = S)) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hc, _⟩
          rw [hise S] at hc; simp at hc; omega
        rw [hflt]
        unfold altSumB
        symm; apply Finset.sum_eq_zero; intro j _
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [hh_pos d hgt]
        · rw [helem_pos j hj]; ring
    · -- Inductive step: `0 < N`
      have hne_α : Nonempty α := Fintype.card_pos_iff.mp (hcard ▸ hN_pos)
      obtain ⟨x₀⟩ := hne_α
      let C := orbitFinset σ x₀
      let r := C.card
      have hx₀C : x₀ ∈ C := (mem_orbitFinset_iff σ x₀ x₀).mpr (Equiv.Perm.SameCycle.refl σ x₀)
      have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨x₀, hx₀C⟩
      have hcard' : Fintype.card {x : α // x ∉ C} < N := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
        have hr_le : r ≤ N := by
          rw [← hcard]; exact Finset.card_le_univ C
        change N - r < N
        omega
      have ih_compl : ∀ (m : ℤ) (M : ℕ), m ≤ 2 * (M : ℤ) →
          invSub (complPerm σ x₀) m = altSumB (hGen (complPerm σ x₀)) M m :=
        ihN _ hcard' {x : α // x ∉ C} rfl (complPerm σ x₀)
      -- Prove for all `d : ℤ` by strong induction on `(d + 1).toNat`
      suffices h_all : ∀ (M : ℕ) (d : ℤ), (d + 1).toNat = M → ∀ B : ℕ, d ≤ 2 * (B : ℤ) →
          invSub σ d = altSumB (hGen σ) B d by
        intro d B hdB
        exact h_all (d + 1).toNat d rfl B hdB
      intro M
      induction M using Nat.strong_induction_on with
      | h M ihM =>
        intro d hdM B hdB
        by_cases hd_neg : d < 0
        · rw [invSub_neg σ hd_neg]
          unfold altSumB
          symm; apply Finset.sum_eq_zero; intro j _
          rw [hGen_neg σ (by omega), mul_zero]
        · push Not at hd_neg
          let K : ℕ := d.toNat + r
          have hB_eq : altSumB (hGen σ) B d = altSumB (hGen σ) K d :=
            altSumB_indep (hGen σ) (fun _ hz => hGen_neg σ hz) hdB (by omega)
          rw [hB_eq]
          -- Compute `altSumB (hGen σ) K d - altSumB (hGen σ) K (d - r)`!
          have hdiff : altSumB (hGen σ) K d - altSumB (hGen σ) K (d - (r : ℤ)) =
              altSumB (hGen (complPerm σ x₀)) K d -
                altSumB (hGen (complPerm σ x₀)) K (d - 2 * (r : ℤ)) := by
            unfold altSumB
            rw [← Finset.sum_sub_distrib]
            have hstep1 : ∑ j ∈ Finset.range (K + 1),
                ((-1 : ℤ) ^ j * elemDet (hGen σ) j * hGen σ (d - 2 * (j : ℤ)) -
                 (-1 : ℤ) ^ j * elemDet (hGen σ) j * hGen σ (d - (r : ℤ) - 2 * (j : ℤ))) =
                ∑ j ∈ Finset.range (K + 1),
                  ((-1 : ℤ) ^ j * elemDet (hGen (complPerm σ x₀)) j -
                    if r ≤ j then (-1 : ℤ) ^ (j - r) * elemDet (hGen (complPerm σ x₀)) (j - r) else 0) *
                    hGen (complPerm σ x₀) (d - 2 * (j : ℤ)) := by
              apply Finset.sum_congr rfl
              intro j _
              have horb := hGen_orbit_rec σ x₀ (d - 2 * (j : ℤ))
              change hGen σ (d - 2 * (j : ℤ)) =
                hGen σ (d - 2 * (j : ℤ) - (r : ℤ)) + hGen (complPerm σ x₀) (d - 2 * (j : ℤ)) at horb
              have harg : d - (r : ℤ) - 2 * (j : ℤ) = d - 2 * (j : ℤ) - (r : ℤ) := by ring
              rw [harg, horb, elemDet_orbit_rec σ x₀ j]
              ring
            rw [hstep1]
            simp_rw [sub_mul]
            rw [Finset.sum_sub_distrib]
            congr 1
            -- Show shifted sum equals `∑ q ∈ range (K + 1), (-1)^q * elemDet (hGen σ') q * hGen σ' (d - 2*r - 2*q)`
            have hsplit1 : Finset.range (K + 1) = Finset.range r ∪ Finset.Ico r (K + 1) := by
              ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have hdisj1 : Disjoint (Finset.range r) (Finset.Ico r (K + 1)) := by
              rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
            conv_lhs => rw [hsplit1, Finset.sum_union hdisj1]
            have hz1 : ∑ j ∈ Finset.range r,
                (if r ≤ j then (-1 : ℤ) ^ (j - r) * elemDet (hGen (complPerm σ x₀)) (j - r) else 0) *
                  hGen (complPerm σ x₀) (d - 2 * (j : ℤ)) = 0 := by
              apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj
              rw [if_neg (by omega), zero_mul]
            rw [hz1, zero_add]
            have hbij : ∑ j ∈ Finset.Ico r (K + 1),
                (if r ≤ j then (-1 : ℤ) ^ (j - r) * elemDet (hGen (complPerm σ x₀)) (j - r) else 0) *
                  hGen (complPerm σ x₀) (d - 2 * (j : ℤ)) =
                ∑ q ∈ Finset.range (K + 1 - r),
                  (-1 : ℤ) ^ q * elemDet (hGen (complPerm σ x₀)) q *
                    hGen (complPerm σ x₀) (d - 2 * (r : ℤ) - 2 * (q : ℤ)) := by
              apply Finset.sum_bij (fun j _ => j - r)
              · intro j hj; simp only [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
              · intro q hq; rw [Finset.mem_range] at hq
                exact ⟨q + r, by simp only [Finset.mem_Ico]; omega, by omega⟩
              · intro j hj; simp only [Finset.mem_Ico] at hj
                rw [if_pos hj.1]
                congr 2; omega
            rw [hbij]
            have hsplit2 : Finset.range (K + 1) = Finset.range (K + 1 - r) ∪ Finset.Ico (K + 1 - r) (K + 1) := by
              ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have hdisj2 : Disjoint (Finset.range (K + 1 - r)) (Finset.Ico (K + 1 - r) (K + 1)) := by
              rw [Finset.disjoint_left]; intro q h1 h2; simp at h1 h2; omega
            conv_rhs => rw [hsplit2, Finset.sum_union hdisj2]
            have hz2 : ∑ q ∈ Finset.Ico (K + 1 - r) (K + 1),
                (-1 : ℤ) ^ q * elemDet (hGen (complPerm σ x₀)) q *
                  hGen (complPerm σ x₀) (d - 2 * (r : ℤ) - 2 * (q : ℤ)) = 0 := by
              apply Finset.sum_eq_zero; intro q hq; simp only [Finset.mem_Ico] at hq
              rw [hGen_neg _ (by omega), mul_zero]
            rw [hz2, add_zero]
          have h_ih_dr : invSub σ (d - (r : ℤ)) = altSumB (hGen σ) K (d - (r : ℤ)) :=
            ihM (d - (r : ℤ) + 1).toNat (by omega) (d - (r : ℤ)) rfl K (by omega)
          have h_orb_dr := invSub_orbit_rec σ x₀ (d - (r : ℤ))
          change invSub σ (d - (r : ℤ)) =
            invSub (complPerm σ x₀) (d - (r : ℤ)) + invSub (complPerm σ x₀) (d - (r : ℤ) - (r : ℤ)) at h_orb_dr
          have h_arg2 : d - (r : ℤ) - (r : ℤ) = d - 2 * (r : ℤ) := by ring
          rw [h_arg2] at h_orb_dr
          have h_orb_d := invSub_orbit_rec σ x₀ d
          change invSub σ d =
            invSub (complPerm σ x₀) d + invSub (complPerm σ x₀) (d - (r : ℤ)) at h_orb_d
          have hc1 := ih_compl d K (by omega)
          have hc2 := ih_compl (d - 2 * (r : ℤ)) K (by omega)
          linarith

lemma invSub_compl {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    invSub σ (k : ℤ) = invSub σ ((n - k : ℕ) : ℤ) := by
  unfold invSub
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [Int.toNat_natCast]
  norm_cast
  apply Finset.card_bij (fun S _ => Finset.univ \ S)
  · intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS.2.1]
    · ext y
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ hyS
        rw [← hS.2.2] at hyS
        exact hx (σ.injective.mem_finset_image.mp hyS)
      · intro hy_notS
        refine ⟨(σ⁻¹ : Equiv.Perm (Fin n)) y, ?_, by simp⟩
        intro hxS
        apply hy_notS
        rw [← hS.2.2]
        simpa using Finset.mem_image_of_mem σ hxS
  · intro S₁ _ S₂ _ heq
    ext x
    have h := Finset.ext_iff.mp heq x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h
    tauto
  · intro T hT
    rw [Finset.mem_filter] at hT
    refine ⟨Finset.univ \ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT.2.1]
      omega
    · ext y
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ hyT
        rw [← hT.2.2] at hyT
        exact hx (σ.injective.mem_finset_image.mp hyT)
      · intro hy_notT
        refine ⟨(σ⁻¹ : Equiv.Perm (Fin n)) y, ?_, by simp⟩
        intro hxT
        apply hy_notT
        rw [← hT.2.2]
        simpa using Finset.mem_image_of_mem σ hxT
    · ext x; simp

private def hookCoeff (k d j : ℕ) (shape : Σ m : Fin (k + 1), Nat.Partition (m : ℕ)) : ℤ :=
  if hd : d ≤ k then
    if hj : 2 * j ≤ d then
      if hj0 : j = 0 then
        if hd0 : d = 0 then
          if shape = ⟨⟨0, Nat.zero_lt_succ k⟩, onePartition 0⟩ then 1 else 0
        else
          if shape = ⟨⟨d, Nat.lt_succ_of_le hd⟩, hookPartition d 0 (by omega)⟩ then 1 else 0
      else
        if hrem : d - 2 * j = 0 then
          if shape = ⟨⟨j, by omega⟩, onePartition j⟩ then (-1 : ℤ) ^ j else 0
        else
          (if shape = ⟨⟨d - 2 * j + j, by omega⟩, hookPartition (d - 2 * j) j (by omega)⟩ then (-1 : ℤ) ^ j else 0) +
          (if shape = ⟨⟨d - 2 * j + 1 + (j - 1), by omega⟩, hookPartition (d - 2 * j + 1) (j - 1) (by omega)⟩ then (-1 : ℤ) ^ j else 0)
    else 0
  else 0

lemma hookCoeff_eval {k n d j : ℕ} (hd : d ≤ k) (σ : Equiv.Perm (Fin n)) :
    (∑ shape : Σ m : Fin (k + 1), Nat.Partition (m : ℕ),
      hookCoeff k d j shape * schurCharacter shape.2 σ) =
      (-1 : ℤ) ^ j * elemDet (symmetricPowerCharacter σ) j *
        symmetricPowerCharacter σ ((d : ℤ) - 2 * (j : ℤ)) := by
  classical
  by_cases hj : 2 * j ≤ d
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · by_cases hd0 : d = 0
      · subst hd0
        have hfun : (fun shape => hookCoeff k 0 0 shape * schurCharacter shape.2 σ) =
            fun shape => if shape = ⟨⟨0, Nat.zero_lt_succ k⟩, onePartition 0⟩ then
              1 * schurCharacter shape.2 σ else 0 := by
          ext shape; unfold hookCoeff
          rw [dif_pos (Nat.zero_le k), dif_pos (le_refl 0), dif_pos rfl, dif_pos rfl]
          split_ifs <;> ring
        simp_rw [hfun]
        rw [Finset.sum_ite_eq' Finset.univ]
        simp [onePartition_schur, elemDet_zero, symmetricPowerCharacter_zero]
      · have hfun : (fun shape => hookCoeff k d 0 shape * schurCharacter shape.2 σ) =
            fun shape => if shape = ⟨⟨d, Nat.lt_succ_of_le hd⟩, hookPartition d 0 (by omega)⟩ then
              1 * schurCharacter shape.2 σ else 0 := by
          ext shape; unfold hookCoeff
          rw [dif_pos hd, dif_pos hj, dif_pos rfl, dif_neg hd0]
          split_ifs <;> ring
        simp_rw [hfun]
        rw [Finset.sum_ite_eq' Finset.univ]
        simp only [Finset.mem_univ, ↓reduceIte, one_mul, elemDet_zero]
        rw [hookPartition_schur d 0 (by omega) σ, hookMat_zero_det]
        simp
    · have hj0 : j ≠ 0 := by omega
      by_cases hrem : d - 2 * j = 0
      · have hfun : (fun shape => hookCoeff k d j shape * schurCharacter shape.2 σ) =
            fun shape => if shape = ⟨⟨j, by omega⟩, onePartition j⟩ then
              (-1 : ℤ) ^ j * schurCharacter shape.2 σ else 0 := by
          ext shape; unfold hookCoeff
          rw [dif_pos hd, dif_pos hj, dif_neg hj0, dif_pos hrem]
          split_ifs <;> ring
        simp_rw [hfun]
        rw [Finset.sum_ite_eq' Finset.univ]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hd_eq : (d : ℤ) - 2 * (j : ℤ) = 0 := by omega
        rw [hd_eq, symmetricPowerCharacter_zero, mul_one, onePartition_schur]
      · let sA : Σ m : Fin (k + 1), Nat.Partition (m : ℕ) :=
          ⟨⟨d - 2 * j + j, by omega⟩, hookPartition (d - 2 * j) j (by omega)⟩
        let sB : Σ m : Fin (k + 1), Nat.Partition (m : ℕ) :=
          ⟨⟨d - 2 * j + 1 + (j - 1), by omega⟩, hookPartition (d - 2 * j + 1) (j - 1) (by omega)⟩
        have hfun : (fun shape => hookCoeff k d j shape * schurCharacter shape.2 σ) =
            fun shape =>
              (if shape = sA then (-1 : ℤ) ^ j * schurCharacter shape.2 σ else 0) +
              (if shape = sB then (-1 : ℤ) ^ j * schurCharacter shape.2 σ else 0) := by
          ext shape; unfold hookCoeff
          rw [dif_pos hd, dif_pos hj, dif_neg hj0, dif_neg hrem]
          change ((if shape = sA then (-1 : ℤ) ^ j else 0) + (if shape = sB then (-1 : ℤ) ^ j else 0)) *
            schurCharacter shape.2 σ = _
          ring_nf
          split_ifs <;> ring
        simp_rw [hfun]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ sA, Finset.sum_ite_eq' Finset.univ sB]
        rw [if_pos (Finset.mem_univ sA), if_pos (Finset.mem_univ sB)]
        change (-1 : ℤ) ^ j * schurCharacter (hookPartition (d - 2 * j) j (by omega)) σ +
            (-1 : ℤ) ^ j * schurCharacter (hookPartition (d - 2 * j + 1) (j - 1) (by omega)) σ = _
        rw [hookPartition_schur (d - 2 * j) j (by omega) σ,
            hookPartition_schur (d - 2 * j + 1) (j - 1) (by omega) σ]
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hj0)
        rw [add_comm 1 s]
        have hsub1 : s + 1 - 1 = s := Nat.add_sub_cancel s 1
        rw [hsub1]
        have hsucc := hookMat_succ_det (symmetricPowerCharacter σ)
          (symmetricPowerCharacter_zero σ) (fun _ hz => symmetricPowerCharacter_neg σ hz)
          (d - 2 * (s + 1)) s
        have hcast : ((d - 2 * (s + 1) : ℕ) : ℤ) = (d : ℤ) - 2 * ((s + 1 : ℕ) : ℤ) := by omega
        rw [hsucc, hcast]
        ring
  · have hlhs : ∑ shape : Σ m : Fin (k + 1), Nat.Partition (m : ℕ),
        hookCoeff k d j shape * schurCharacter shape.2 σ = 0 := by
      apply Finset.sum_eq_zero
      intro shape _
      unfold hookCoeff
      rw [dif_pos hd, dif_neg hj, zero_mul]
    rw [hlhs, symmetricPowerCharacter_neg σ (by omega), mul_zero]

lemma hookCoeff_top_zero_of_lt {k d j : ℕ} (hd : d < k) (hk : 1 ≤ k) :
    hookCoeff k d j ⟨⟨k, Nat.lt_succ_self k⟩, hookPartition k 0 hk⟩ = 0 := by
  classical
  unfold hookCoeff
  rw [dif_pos (by omega : d ≤ k)]
  by_cases hj : 2 * j ≤ d
  · rw [dif_pos hj]
    by_cases hj0 : j = 0
    · rw [dif_pos hj0]
      by_cases hd0 : d = 0
      · rw [dif_pos hd0, if_neg]
        intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
      · rw [dif_neg hd0, if_neg]
        intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
    · rw [dif_neg hj0]
      by_cases hrem : d - 2 * j = 0
      · rw [dif_pos hrem, if_neg]
        intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
      · rw [dif_neg hrem, if_neg, if_neg, add_zero]
        · intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
  · rw [dif_neg hj]

lemma hookCoeff_top_at_k {k j : ℕ} (hk : 1 ≤ k) :
    hookCoeff k k j ⟨⟨k, Nat.lt_succ_self k⟩, hookPartition k 0 hk⟩ = if j = 0 then 1 else 0 := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · unfold hookCoeff
    rw [dif_pos (le_refl k), dif_pos (by omega), dif_pos rfl, dif_neg (by omega), if_pos rfl]
    simp
  · have hj0 : j ≠ 0 := by omega
    rw [if_neg hj0]
    unfold hookCoeff
    rw [dif_pos (le_refl k)]
    by_cases hj : 2 * j ≤ k
    · rw [dif_pos hj, dif_neg hj0]
      by_cases hrem : k - 2 * j = 0
      · rw [dif_pos hrem, if_neg]
        intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
      · rw [dif_neg hrem, if_neg, if_neg, add_zero]
        · intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
    · rw [dif_neg hj]

lemma invSub_eq_schur_sum {k n d : ℕ} (hd : d ≤ k) (σ : Equiv.Perm (Fin n)) :
    invSub σ (d : ℤ) =
      ∑ shape : Σ m : Fin (k + 1), Nat.Partition (m : ℕ),
        (∑ j ∈ Finset.range (d + 1), hookCoeff k d j shape) * schurCharacter shape.2 σ := by
  have halt := invSub_eq_altSumB_aux n (Fin n) (Fintype.card_fin n) σ (d : ℤ) d (by omega)
  have hhGen : hGen σ = symmetricPowerCharacter σ := rfl
  rw [hhGen] at halt
  rw [halt]
  unfold altSumB
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact (hookCoeff_eval hd σ).symm

lemma not_linearIndependent_inhomog_lt {k n : ℕ} (hn : n < 2 * k) :
    ¬ LinearIndependent ℂ
      (fun (shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape.2 σ : ℂ)) := by
  by_cases hnk : n < k
  · intro hli
    let emb : Nat.Partition k → Σ d : Fin (k + 1), Nat.Partition (d : ℕ) :=
      fun p => ⟨⟨k, Nat.lt_succ_self k⟩, p⟩
    have hinj : Function.Injective emb := fun p₁ p₂ h => eq_of_heq (Sigma.ext_iff.mp h).2
    exact not_linearIndependent_homog_lt hnk (hli.comp emb hinj)
  · push Not at hnk
    have hk1 : 1 ≤ k := by omega
    have hnk_sub : n - k < k := by omega
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let c : (Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) → ℂ := fun shape =>
      ((∑ j ∈ Finset.range (k + 1), hookCoeff k k j shape) -
       (∑ j ∈ Finset.range (n - k + 1), hookCoeff k (n - k) j shape) : ℤ)
    have hsum : ∑ shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ),
        c shape • (fun σ : Equiv.Perm (Fin n) => (schurCharacter shape.2 σ : ℂ)) = 0 := by
      ext σ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h_int : (∑ shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ),
          ((∑ j ∈ Finset.range (k + 1), hookCoeff k k j shape) -
           (∑ j ∈ Finset.range (n - k + 1), hookCoeff k (n - k) j shape)) *
            schurCharacter shape.2 σ) = 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← invSub_eq_schur_sum (le_refl k) σ,
            ← invSub_eq_schur_sum (by omega : n - k ≤ k) σ, invSub_compl hnk σ, sub_self]
      dsimp [c]
      exact_mod_cast h_int
    let topShape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ) :=
      ⟨⟨k, Nat.lt_succ_self k⟩, hookPartition k 0 hk1⟩
    have htop0 := hli c hsum topShape
    have htop1 : c topShape = 1 := by
      dsimp [c, topShape]
      have hs1 : ∑ j ∈ Finset.range (k + 1),
          hookCoeff k k j ⟨⟨k, Nat.lt_succ_self k⟩, hookPartition k 0 hk1⟩ = 1 := by
        simp_rw [hookCoeff_top_at_k hk1]
        rw [Finset.sum_ite_eq' (Finset.range (k + 1)) 0]
        simp
      have hs2 : ∑ j ∈ Finset.range (n - k + 1),
          hookCoeff k (n - k) j ⟨⟨k, Nat.lt_succ_self k⟩, hookPartition k 0 hk1⟩ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact hookCoeff_top_zero_of_lt hnk_sub hk1
      rw [hs1, hs2]
      norm_num
    rw [htop1] at htop0
    exact one_ne_zero htop0

lemma homog_upper_of_H1 {k : ℕ}
    (h1 : LinearIndependent ℂ
      (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin k)) =>
        (shape.parts.map (fun d : ℕ =>
          (((Finset.univ : Finset (Sym (Fin k) d)).filter
            (fun s => Sym.map σ s = s)).card : ℂ))).prod)) :
    LinearIndependent ℂ
      (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin k)) =>
        (schurCharacter shape σ : ℂ)) := by
  classical
  choose c hc_diag hc_tri hc_eval using fun shape : Nat.Partition k => jtDet_unitriangular (n := k) shape
  apply linearIndependent_of_upper_unitriangular (wtRank k) _
    (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin k)) => hProd shape σ) c
    hc_diag hc_tri
  · intro shape
    ext σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hc_eval shape σ
  · exact h1

lemma inhomog_upper_of_H2 {k : ℕ}
    (h2 : LinearIndependent ℂ
      (fun (shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin (2 * k))) =>
        (shape.2.parts.map (fun d : ℕ =>
          (((Finset.univ : Finset (Sym (Fin (2 * k)) d)).filter
            (fun s => Sym.map σ s = s)).card : ℂ))).prod)) :
    LinearIndependent ℂ
      (fun (shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin (2 * k))) =>
        (schurCharacter shape.2 σ : ℂ)) := by
  classical
  choose c hc_diag hc_tri hc_eval using
    fun (d : ℕ) (p : Nat.Partition d) => jtDet_unitriangular (n := 2 * k) p
  let cSigma : (Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) →
      (Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) → ℂ :=
    fun s₁ s₂ => if h : s₁.1 = s₂.1 then c s₁.1.val s₁.2 (cast (by rw [h]) s₂.2) else 0
  let rkSigma : (Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) → ℕ :=
    fun s => wtRank s.1.val s.2
  apply linearIndependent_of_upper_unitriangular rkSigma _
    (fun (shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin (2 * k))) =>
      hProd shape.2 σ) cSigma
  · intro s
    dsimp [cSigma]
    rw [if_pos rfl]
    exact hc_diag s.1.val s.2
  · rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ hne hcz
    dsimp [cSigma] at hcz
    split_ifs at hcz with hd
    · cases hd
      dsimp [rkSigma]
      have hp_ne : p₁ ≠ p₂ := fun hp => hne (by subst hp; rfl)
      exact hc_tri d₁.val p₁ p₂ hp_ne hcz
    · contradiction
  · rintro ⟨d₁, p₁⟩
    ext σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc_eval d₁.val p₁ σ]
    -- Sum over `Σ d, Nat.Partition d` collapses to fiber over `d₁`!
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single d₁]
    · apply Finset.sum_congr rfl
      intro p₂ _
      dsimp [cSigma]
      rw [if_pos rfl]
    · intro d₂ _ hd₂
      apply Finset.sum_eq_zero
      intro p₂ _
      dsimp [cSigma]
      rw [dif_neg hd₂.symm, zero_mul]
    · simp
  · exact h2


end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_66311.main := by
  intro h1 h2 k
  refine ⟨⟨homog_upper_of_H1 (h1 k), ?_⟩, ⟨inhomog_upper_of_H2 (h2 k), ?_⟩⟩
  · intro n hn
    by_contra hlt
    exact not_linearIndependent_homog_lt (not_le.mp hlt) hn
  · intro n hn
    by_contra hlt
    exact not_linearIndependent_inhomog_lt (not_le.mp hlt) hn

end OMA.R_mo_66311_R1
