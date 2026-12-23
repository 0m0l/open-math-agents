import OMAReductions.R_wp_borromean_rings_R1

namespace OMA.R_wp_borromean_rings_R1

open OMA.S_wp_borromean_rings Set

namespace Picking

open scoped Classical
noncomputable section

/- We count permutations on a finite set of sites. Each site has a
neighborhood containing itself. Among its neighbors, a winner has
smallest rank after permutation. -/
section Counting

variable {α : Type} [Fintype α] (N : α → Finset α) (r : α → ℕ)

def Wins (σ : Equiv.Perm α) (x : α) : Prop :=
  ∀ y ∈ N x, r (σ x) ≤ r (σ y)

def Miss (S : Finset α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ => ∀ x ∈ S, ¬ Wins N r σ x

lemma mem_miss {S : Finset α} {σ : Equiv.Perm α} :
    σ ∈ Miss N r S ↔ ∀ x ∈ S, ¬ Wins N r σ x := by
  simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and]

def flipAt (x y : α) (σ : Equiv.Perm α) : Equiv.Perm α :=
  (Equiv.swap x y).trans σ

omit [Fintype α] in
lemma flip_back (x y : α) (σ : Equiv.Perm α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext a
  change σ (Equiv.swap x y (Equiv.swap x y a)) = σ a
  simp

omit [Fintype α] in
lemma flip_win {x y : α} {σ : Equiv.Perm α} (hx : x ∈ N x) (hy : y ∈ N x)
    (hm : ∀ a ∈ N x, r (σ y) ≤ r (σ a)) : Wins N r (flipAt x y σ) x := by
  intro a ha
  change r (σ (Equiv.swap x y x)) ≤ r (σ (Equiv.swap x y a))
  rw [Equiv.swap_apply_left]
  apply hm
  by_cases h : a = x
  · rw [h, Equiv.swap_apply_left]
    exact hy
  by_cases h' : a = y
  · rw [h', Equiv.swap_apply_right]
    exact hx
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

lemma flip_miss (hself : ∀ a, a ∈ N a) {x y : α} {σ : Equiv.Perm α} {S : Finset α}
    (hy : y ∈ N x) (hd : ∀ a ∈ S, Disjoint (N x) (N a)) (hs : σ ∈ Miss N r S) :
    flipAt x y σ ∈ Miss N r S := by
  apply (mem_miss N r).mpr
  intro a ha hw
  have hfix (b : α) (hb : b ∈ N a) : flipAt x y σ b = σ b := by
    have hn := Finset.disjoint_left.mp (hd a ha)
    change σ (Equiv.swap x y b) = σ b
    rw [Equiv.swap_apply_of_ne_of_ne (show b ≠ x by
      rintro rfl
      exact hn (hself _) hb) (show b ≠ y by
      rintro rfl
      exact hn hy hb)]
  apply (mem_miss N r).mp hs a ha
  intro b hb
  rw [← hfix a (hself a), ← hfix b hb]
  exact hw b hb

/- Swap the best neighbor with x and record that neighbor. The old
misses on disjoint neighborhoods survive, and swapping back recovers
the original permutation. -/
lemma miss_step {M : ℕ} (hM : 0 < M) (hself : ∀ a, a ∈ N a)
    (hsize : ∀ a, (N a).card ≤ M) (x : α) (S : Finset α)
    (hd : ∀ a ∈ S, Disjoint (N x) (N a)) :
    (1 + 1 / (M : ℝ)) * ((Miss N r (insert x S)).card : ℝ) ≤ (Miss N r S).card := by
  let L := Miss N r (insert x S)
  let W := (Miss N r S).filter fun σ => Wins N r σ x
  have old {σ} (h : σ ∈ L) : σ ∈ Miss N r S :=
    (mem_miss N r).mpr fun a ha => (mem_miss N r).mp h a (Finset.mem_insert.mpr (Or.inr ha))
  have hu : L ∪ W ⊆ Miss N r S := by
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h | h
    · exact old h
    · exact (Finset.mem_filter.mp h).1
  have hdis : Disjoint L W := by
    apply Finset.disjoint_left.mpr
    intro σ hl hw
    exact (mem_miss N r).mp hl x (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hw).2
  have hadd := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hdis] at hadd
  let back : α × Equiv.Perm α → Equiv.Perm α := fun p => flipAt x p.1 p.2
  have hsub : L ⊆ ((N x) ×ˢ W).image back := by
    intro σ hσ
    obtain ⟨y, hy, hm⟩ := Finset.exists_min_image (N x) (fun b => r (σ b)) ⟨x, hself x⟩
    apply Finset.mem_image.mpr
    refine ⟨(y, flipAt x y σ), Finset.mem_product.mpr ⟨hy, ?_⟩, flip_back x y σ⟩
    exact Finset.mem_filter.mpr
      ⟨flip_miss N r hself hy hd (old hσ), flip_win N r (hself x) hy hm⟩
  have hmul : L.card ≤ M * W.card := by
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product] at h
    exact h.trans (Nat.mul_le_mul_right _ (hsize x))
  have ha : (L.card : ℝ) + W.card ≤ (Miss N r S).card := by exact_mod_cast hadd
  have hb : (L.card : ℝ) ≤ (M : ℝ) * W.card := by exact_mod_cast hmul
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  rw [add_mul, one_mul, one_div]
  apply le_trans _ ha
  exact add_le_add le_rfl ((inv_mul_le_iff₀ hm).mpr hb)

lemma miss_bound {M : ℕ} (hM : 0 < M) (hself : ∀ a, a ∈ N a)
    (hsize : ∀ a, (N a).card ≤ M) (S : Finset α)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (N a) (N b)) :
    (1 + 1 / (M : ℝ))^S.card * ((Miss N r S).card : ℝ) ≤
      (Fintype.card (Equiv.Perm α) : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    exact_mod_cast Finset.card_le_univ (Miss N r ∅)
  | @insert x S hx ih =>
    have sub : ∀ a ∈ S, a ∈ insert x S := fun a ha => Finset.mem_insert.mpr (Or.inr ha)
    have hx' := Finset.mem_insert_self x S
    have h := miss_step N r hM hself hsize x S (by
      intro a ha
      exact hd x hx' a (sub a ha) (by rintro rfl; contradiction))
    rw [Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left h ?_) ?_
    · positivity
    exact ih fun a ha b hb => hd a (sub a ha) b (sub b hb)

lemma block_bound {M K : ℕ} (hM : 0 < M) (hself : ∀ a, a ∈ N a)
    (hsize : ∀ a, (N a).card ≤ M) (S : Finset α) (hs : M*K ≤ S.card)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (N a) (N b)) :
    2^K * (Miss N r S).card ≤ Fintype.card (Equiv.Perm α) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : (2 : ℝ) ≤ (1 + 1 / (M : ℝ))^M := by
    calc
      (2 : ℝ) = 1 + (M : ℝ) * (1 / (M : ℝ)) := by
        rw [one_div, mul_inv_cancel₀ hm.ne']
        norm_num
      _ ≤ _ := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (M : ℝ) by
        linarith only [show (0 : ℝ) < 1 / (M : ℝ) by positivity]) M
  have hp : (2 : ℝ)^K ≤ (1 + 1 / (M : ℝ))^S.card := by
    have h := pow_le_pow_left₀ (by norm_num) hb K
    rw [← pow_mul] at h
    exact h.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hs)
  have h := (mul_le_mul_of_nonneg_right hp
    (show 0 ≤ ((Miss N r S).card : ℝ) by positivity)).trans (miss_bound N r hM hself hsize S hd)
  exact_mod_cast h

/- The union of the sets of permutations missing individual tests
has strictly fewer elements than the entire permutation group. -/
lemma select_all {τ : Type} (T : Finset τ) (hit : τ → α → Prop)
    {M K : ℕ} (hM : 0 < M) (hself : ∀ a, a ∈ N a)
    (hsize : ∀ a, (N a).card ≤ M)
    (hsymm : ∀ a b, a ∈ N b → b ∈ N a) (hT : T.card < 2^K)
    (ht : ∀ t ∈ T, ∃ S : Finset α, M*K ≤ S.card ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (N a) (N b)) ∧
      ∀ a ∈ S, hit t a) :
    ∃ P : Finset α, (∀ a ∈ P, ∀ b ∈ P, a ≠ b → b ∉ N a) ∧
      ∀ t ∈ T, ∃ a ∈ P, hit t a := by
  let rank := fun a : α => (Fintype.equivFin α a).val
  have hr : Function.Injective rank := fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)
  let bad := fun t => (Finset.univ : Finset (Equiv.Perm α)).filter
    fun σ => ¬ ∃ a, Wins N rank σ a ∧ hit t a
  let total := Fintype.card (Equiv.Perm α)
  have hbad (t) (h : t ∈ T) : 2^K * (bad t).card ≤ total := by
    obtain ⟨S, hs, hd, hh⟩ := ht t h
    have hsub : bad t ⊆ Miss N rank S := by
      intro σ hσ
      apply (mem_miss N rank).mpr
      intro a ha hw
      exact (Finset.mem_filter.mp hσ).2 ⟨a, hw, hh a ha⟩
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans
      (block_bound N rank hM hself hsize S hs hd)
  have hpos : 0 < total := Fintype.card_pos
  have hint : 2^K * (T.biUnion bad).card < 2^K * total := by
    calc
      _ ≤ 2^K * ∑ t ∈ T, (bad t).card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_biUnion_le
      _ = ∑ t ∈ T, 2^K * (bad t).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _t ∈ T, total := Finset.sum_le_sum hbad
      _ = T.card * total := by rw [Finset.sum_const, smul_eq_mul]
      _ < _ := Nat.mul_lt_mul_of_pos_right hT hpos
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ T.biUnion bad := by
    by_contra! h
    have hle : (Finset.univ : Finset (Equiv.Perm α)) ⊆ T.biUnion bad := fun σ _ => h σ
    have hle' : total ≤ (T.biUnion bad).card := by
      simpa only [Finset.card_univ, total] using Finset.card_le_card hle
    exact hint.not_ge (Nat.mul_le_mul_left _ hle')
  refine ⟨Finset.univ.filter (fun a => Wins N rank σ a), ?_, ?_⟩
  · intro a ha b hb hn hba
    have ha' : Wins N rank σ a := (Finset.mem_filter.mp ha).2
    have hb' : Wins N rank σ b := (Finset.mem_filter.mp hb).2
    exact hn (σ.injective (hr (le_antisymm (ha' b hba) (hb' a (hsymm b a hba)))))
  · intro t h
    have hh : ∃ a, Wins N rank σ a ∧ hit t a := by
      by_contra hb
      exact hσ (Finset.mem_biUnion.mpr ⟨t, h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
    obtain ⟨a, hw, hh⟩ := hh
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hh⟩

end Counting

/- Squared Euclidean distances in the coordinates of H1. -/
def D (x y : Space) : ℝ := ∑ i, (x i - y i)^2

def ε : ℝ := ((10 : ℝ)^30)⁻¹

def ρ : ℝ := 1 - 10*ε

def pole : Space := ![0,0,1]

def Site (c : Space) : Prop :=
  (∀ i, ∃ m : ℤ, c i = m * (ε/20)) ∧
  D c 0 ≤ ρ^2 ∧ (10*ε)^2 < D c (ρ • pole) ∧ (10*ε)^2 < D c (-ρ • pole)

def Grid (x : Space) : Prop := ∀ i, |x i| ≤ 1 ∧ ∃ m : ℤ, x i = m * (ε/100)

def Test (p v : Space) : Prop :=
  D p 0 ≤ (ρ + 51*ε/100)^2 ∧ (99/100)^2 ≤ D v 0 ∧ D v 0 ≤ (101/100)^2 ∧
  (∑ i, p i * v i) ≤ 2*ε/100

def sample (p v : Space) (j : ℕ) : Space := p + (40*(j:ℝ)*ε) • v

def Hit (p v c : Space) : Prop :=
  ∃ j : ℕ, j < 10^12 ∧ D (sample p v j) c ≤ (65*ε/100)^2

lemma eps_pos : 0 < ε := by norm_num [ε]

lemma D_symm (x y : Space) : D x y = D y x := by
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma coord_bound {x y : Space} {a : ℝ} (ha : 0 ≤ a) (h : D x y ≤ a^2) (i : Fin 3) :
    |x i - y i| ≤ a := by
  rw [← sq_le_sq₀ (abs_nonneg _) ha, sq_abs]
  exact le_trans (Finset.single_le_sum (f := fun j => (x j - y j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h

/- A triangle estimate using the scaled sum of squares. -/
set_option maxHeartbeats 600000 in
lemma D_tri {x y z : Space} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : D x y ≤ a^2) (hy : D y z ≤ b^2) : D x z ≤ (a+b)^2 := by
  have h : 0 ≤ ∑ i, (b * (x i - y i) - a * (y i - z i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
  simp only [D, Fin.sum_univ_three] at h hx hy ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hx (show 0 ≤ b * (a+b) by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ a * (a+b) by positivity)]

/- A translated cubic grid covering exactly the needed coordinate offsets. -/
lemma box (x : Space) (h : ℝ) (hh : 0 < h) (B : ℤ) :
    ∃ Q : Finset Space, Q.card ≤ ((B + 1 - -B).toNat)^3 ∧
      ∀ y : Space, (∀ i, |y i - x i| ≤ B*h) →
        (∀ i, ∃ m : ℤ, y i - x i = m * h) → y ∈ Q := by
  let I := Finset.Icc (-B) B
  let f : (Fin 3 → ↥I) → Space := fun u i => x i + ((u i).val : ℝ) * h
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    unfold I
    simp only [Int.card_Icc, le_refl]
  · intro y hy hm
    choose m hm using hm
    have hi (i) : m i ∈ I := by
      have h' := hy i
      rw [hm, abs_le, ← neg_mul, ← Int.cast_neg] at h'
      have lo : ((-B : ℤ) : ℝ) ≤ m i := le_of_mul_le_mul_right h'.1 hh
      have up : (m i : ℝ) ≤ B := le_of_mul_le_mul_right h'.2 hh
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast lo, by exact_mod_cast up⟩
    refine Finset.mem_image.mpr ⟨fun i => ⟨m i, hi i⟩, Finset.mem_univ _, ?_⟩
    funext i
    change x i + (m i : ℝ) * h = y i
    linarith only [hm i]

lemma test_list :
    ∃ T : Finset (Space × Space), T.card < 2^1000 ∧ (∀ t ∈ T, Test t.1 t.2) ∧
      ∀ p v : Space, Grid p → Grid v → Test p v → (p,v) ∈ T := by
  obtain ⟨Q, hq, cover⟩ := box 0 (ε/100) (by norm_num [ε]) (10^32)
  have hg {p : Space} (hp : Grid p) : p ∈ Q := by
    apply cover
    · intro i
      rw [Pi.zero_apply, sub_zero]
      exact (hp i).1.trans (by norm_num [ε])
    · intro i
      rw [Pi.zero_apply, sub_zero]
      exact (hp i).2
  refine ⟨(Q ×ˢ Q).filter (fun t => Test t.1 t.2), ?_, fun _ h => (Finset.mem_filter.mp h).2,
    fun _ _ ha hb ht => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg ha, hg hb⟩, ht⟩⟩
  apply lt_of_le_of_lt (Finset.card_filter_le _ _)
  rw [Finset.card_product]
  exact (Nat.mul_le_mul hq hq).trans_lt (by decide +kernel)

lemma site_list : ∃ A : Finset Space, ∀ x, x ∈ A ↔ Site x := by
  obtain ⟨Q, _, cover⟩ := box 0 (ε/20) (by norm_num [ε]) (10^32)
  refine ⟨Q.filter Site, fun x => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  apply cover
  · intro i
    exact (coord_bound (by norm_num [ρ, ε] : 0 ≤ ρ) hx.2.1 i).trans (by norm_num [ρ, ε])
  · intro i
    rw [Pi.zero_apply, sub_zero]
    exact hx.1 i

def nbr {A : Finset Space} (x : ↥A) : Finset ↥A :=
  Finset.univ.filter fun y => D x.val y.val ≤ (5*ε)^2

lemma mem_nbr {A : Finset Space} {x y : ↥A} :
    y ∈ nbr x ↔ D x.val y.val ≤ (5*ε)^2 := by
  simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]

lemma nbr_self {A : Finset Space} (x : ↥A) : x ∈ nbr x := by
  apply mem_nbr.mpr
  simpa [D] using sq_nonneg (5*ε)

lemma nbr_symm {A : Finset Space} (x y : ↥A) (h : x ∈ nbr y) : y ∈ nbr x := by
  rw [mem_nbr, D_symm]
  exact mem_nbr.mp h

lemma nbr_size {A : Finset Space} (hA : ∀ x, x ∈ A ↔ Site x) (x : ↥A) :
    (nbr x).card ≤ 10^7 := by
  obtain ⟨Q, hq, cover⟩ := box x.val (ε/20) (by norm_num [ε]) 100
  have hin (y : ↥A) (hy : y ∈ nbr x) : y.val ∈ Q := by
    apply cover
    · intro i
      have h : D y.val x.val ≤ (5*ε)^2 := mem_nbr.mp (nbr_symm _ _ hy)
      exact (coord_bound (by norm_num [ε] : 0 ≤ 5*ε) h i).trans (by norm_num [ε])
    · intro i
      obtain ⟨m, hm⟩ := ((hA _).mp x.property).1 i
      obtain ⟨n, hn⟩ := ((hA _).mp y.property).1 i
      exact ⟨n - m, by rw [hm, hn, Int.cast_sub, sub_mul]⟩
  have hb : (nbr x).image Subtype.val ⊆ Q := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact hin y hy
  have hs := Finset.card_le_card hb
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hs
  exact hs.trans (hq.trans (by decide +kernel))

/- At these times we have considerable slack in the radial bound. -/
set_option maxHeartbeats 600000 in
lemma sample_radius {p v : Space} (ht : Test p v) {j : ℕ} (hj : j < 10^12) :
    D (sample p v j) 0 ≤ (ρ + 54*ε/100)^2 := by
  let t := 40 * (j:ℝ) * ε
  have he := eps_pos
  have hj' : (j : ℝ) ≤ 10^12 := by exact_mod_cast hj.le
  have h0 : 0 ≤ t := by dsimp [t]; positivity
  have hu : t ≤ 40 * (10:ℝ)^12 * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' (by norm_num)) he.le
  have h1 : t ≤ 1/10 := hu.trans (by norm_num [ε])
  have h2 : t^2 ≤ ε/100 := (pow_le_pow_left₀ h0 hu 2).trans (by norm_num [ε])
  rcases ht with ⟨hp, _, hv, hd⟩
  have iden : D (sample p v j) 0 =
      D p 0 + 2*t*(∑ i, p i * v i) + t^2 * D v 0 := by
    simp only [D, sample, t, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    ring
  rw [iden]
  have hmid := (mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*t by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ 2*ε/100 by positivity))
  have hend := (mul_le_mul_of_nonneg_left hv (sq_nonneg t)).trans
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg (101/100 : ℝ)))
  exact (add_le_add (add_le_add hp hmid) hend).trans (by norm_num [ρ, ε])

lemma far_ordered {p v : Space} (ht : Test p v) {j l : ℕ} (hj : j < l) :
    (30*ε)^2 < D (sample p v j) (sample p v l) := by
  have h : D (sample p v j) (sample p v l) =
      (40*((l:ℝ) - j)*ε)^2 * D v 0 := by
    unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [sample, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  rw [h]
  have hl : (j:ℝ) + 1 ≤ l := by exact_mod_cast (show j + 1 ≤ l by omega)
  have he := eps_pos
  have hle : 40*ε ≤ 40*((l:ℝ) - j)*ε := by
    apply mul_le_mul_of_nonneg_right _ he.le
    linarith
  apply lt_of_lt_of_le _ (mul_le_mul (pow_le_pow_left₀ (by positivity) hle 2)
    ht.2.1 (sq_nonneg _) (sq_nonneg _))
  norm_num [ε]

lemma far {p v : Space} (ht : Test p v) {j l : ℕ} (hj : j ≠ l) :
    (30*ε)^2 < D (sample p v j) (sample p v l) := by
  rcases lt_or_gt_of_ne hj with h | h
  · exact far_ordered ht h
  rw [D_symm]
  exact far_ordered ht h

/- A fixed ball of radius 12ε excludes at most one sample. -/
def excluded (p v z : Space) : Finset ℕ :=
  (Finset.range (10^12)).filter fun j => D (sample p v j) z ≤ (12*ε)^2

lemma excluded_card {p v : Space} (ht : Test p v) (z : Space) :
    (excluded p v z).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hne
  have he : 0 < 12*ε := by norm_num [ε]
  have hi' : D (sample p v i) z ≤ (12*ε)^2 := (Finset.mem_filter.mp hi).2
  have hj' : D z (sample p v j) ≤ (12*ε)^2 := by
    rw [D_symm]
    exact (Finset.mem_filter.mp hj).2
  exact (far ht hne).not_ge ((D_tri he he hi' hj').trans (by norm_num [ε]))

lemma remaining {p v : Space} (ht : Test p v) :
    ∃ J : Finset ℕ, 10^7 * 1000 ≤ J.card ∧
      ∀ j ∈ J, j < 10^12 ∧ (12*ε)^2 < D (sample p v j) (ρ • pole) ∧
        (12*ε)^2 < D (sample p v j) (-ρ • pole) := by
  let R := Finset.range (10^12)
  let B := excluded p v (ρ • pole) ∪ excluded p v (-ρ • pole)
  have hB : B.card ≤ 1 + 1 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (excluded_card ht _) (excluded_card ht _))
  refine ⟨R \ B, ?_, ?_⟩
  · have h : (R \ B).card + (R ∩ B).card = R.card := by
      apply Finset.card_sdiff_add_card_inter
    have h' : (R ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hr : R.card = 10^12 := Finset.card_range _
    omega
  · intro j hj
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hj
    refine ⟨Finset.mem_range.mp h, lt_of_not_ge ?_, lt_of_not_ge ?_⟩
    · exact fun hbad => hn (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h, hbad⟩)))
    · exact fun hbad => hn (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨h, hbad⟩)))

lemma round_site (x : Space) :
    ∃ c : Space, (∀ i, ∃ m : ℤ, c i = m * (ε/20)) ∧ D c x ≤ (ε/20)^2 := by
  let m := fun i => ⌊x i / (ε/20) + 1/2⌋
  let c : Space := fun i => (m i : ℝ)*(ε/20)
  refine ⟨c, fun i => ⟨m i, rfl⟩, ?_⟩
  have he : 0 < ε/20 := by norm_num [ε]
  have hi (i) : (c i - x i)^2 ≤ (ε/40)^2 := by
    have hm : (m i : ℝ) ≤ x i / (ε/20) + 1/2 ∧
        x i / (ε/20) + 1/2 < (m i : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have h1 := mul_le_mul_of_nonneg_right hm.1 he.le
    have h2 := mul_lt_mul_of_pos_right hm.2 he
    rw [add_mul, div_mul_cancel₀ _ he.ne'] at h1 h2
    dsimp only [c]
    rw [sq_le_sq, abs_of_pos (by norm_num [ε] : 0 < ε/40), abs_le]
    constructor <;> linarith only [h1, h2]
  unfold D
  rw [Fin.sum_univ_three]
  linarith only [hi 0, hi 1, hi 2, sq_nonneg ε]

/- Shrink uniformly before rounding. On the entire sample region
this costs at most 0.60ε and puts the point at least 0.05ε inside. -/
lemma shrink {y : Space} (h : D y 0 ≤ (ρ + 54*ε/100)^2) :
    ∃ x : Space, D y x ≤ (60*ε/100)^2 ∧ D x 0 ≤ (ρ - ε/20)^2 := by
  let a := 60*ε/100
  let x := (1 - a) • y
  have hdiff : D y x = a^2 * D y 0 := by
    unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [x, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hx : D x 0 = (1-a)^2 * D y 0 := by
    unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [x, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  refine ⟨x, ?_, ?_⟩
  · rw [hdiff]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans (by norm_num [a, ρ, ε])
  · rw [hx]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg (1-a))).trans (by norm_num [a, ρ, ε])

lemma clearance {y c z : Space} (hy : (12*ε)^2 < D y z)
    (hc : D y c ≤ (65*ε/100)^2) : (10*ε)^2 < D c z := by
  by_contra! h
  have h' := D_tri (by norm_num [ε] : 0 < 65*ε/100) (by norm_num [ε] : 0 < 10*ε) hc h
  exact hy.not_ge (h'.trans (by norm_num [ε]))

lemma nearby {y : Space} (h : D y 0 ≤ (ρ + 54*ε/100)^2)
    (hp : (12*ε)^2 < D y (ρ • pole)) (hn : (12*ε)^2 < D y (-ρ • pole)) :
    ∃ c : Space, Site c ∧ D y c ≤ (65*ε/100)^2 := by
  obtain ⟨x, hyx, hx⟩ := shrink h
  obtain ⟨c, hm, hc⟩ := round_site x
  have he : 0 < ε/20 := by norm_num [ε]
  have hxc : D x c ≤ (ε/20)^2 := by rw [D_symm]; exact hc
  have hyc : D y c ≤ (65*ε/100)^2 :=
    (D_tri (by norm_num [ε] : 0 < 60*ε/100) he hyx hxc).trans (by norm_num [ε])
  have hrad : D c 0 ≤ ρ^2 :=
    (D_tri he (by norm_num [ρ, ε] : 0 < ρ - ε/20) hc hx).trans (by norm_num [ρ, ε])
  exact ⟨c, ⟨hm, hrad, clearance hp hyc, clearance hn hyc⟩, hyc⟩

lemma reach {A : Finset Space} {y : Space} {x z : ↥A}
    (hx : D y x.val ≤ (65*ε/100)^2) (hz : z ∈ nbr x) :
    D y z.val ≤ (6*ε)^2 :=
  (D_tri (by norm_num [ε] : 0 < 65*ε/100) (by norm_num [ε] : 0 < 5*ε)
    hx (mem_nbr.mp hz)).trans (by norm_num [ε])

lemma separate {A : Finset Space} {p v : Space} (ht : Test p v)
    {i j : ℕ} (hne : i ≠ j) {x y : ↥A}
    (hx : D (sample p v i) x.val ≤ (65*ε/100)^2)
    (hy : D (sample p v j) y.val ≤ (65*ε/100)^2) :
    Disjoint (nbr x) (nbr y) := by
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  have h' := reach hy hzy
  rw [D_symm] at h'
  have he : 0 < 6*ε := by norm_num [ε]
  exact (far ht hne).not_ge ((D_tri he he (reach hx hzx) h').trans (by norm_num [ε]))

lemma targets {A : Finset Space} (hA : ∀ x, x ∈ A ↔ Site x) {p v : Space} (ht : Test p v) :
    ∃ S : Finset ↥A, 10^7 * 1000 ≤ S.card ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (nbr a) (nbr b)) ∧
      ∀ a ∈ S, Hit p v a.val := by
  obtain ⟨J, hJ, htJ⟩ := remaining ht
  have choose_site (j : ↥J) : ∃ x : ↥A, D (sample p v j.val) x.val ≤ (65*ε/100)^2 := by
    obtain ⟨hj, hp, hn⟩ := htJ _ j.property
    obtain ⟨c, hc, hd⟩ := nearby (sample_radius ht hj) hp hn
    exact ⟨⟨c, (hA c).mpr hc⟩, hd⟩
  choose f hf using choose_site
  have dis (i j : ↥J) (hne : i ≠ j) : Disjoint (nbr (f i)) (nbr (f j)) :=
    separate ht (fun h => hne (Subtype.ext h)) (hf i) (hf j)
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hne
    have h' := dis i j hne
    rw [h] at h'
    exact Finset.disjoint_left.mp h' (nbr_self _) (nbr_self _)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    exact hJ
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact dis i j (fun h => hne (congrArg f h))
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨j.val, (htJ _ j.property).1, hf j⟩

end
end Picking

open Picking

theorem H1_holds : H1 := by
  classical
  obtain ⟨A, hA⟩ := site_list
  obtain ⟨T, hT, good, cover⟩ := test_list
  let asks := fun (t : Space × Space) (a : ↥A) => Hit t.1 t.2 a.val
  obtain ⟨P, hsep, hh⟩ := select_all nbr T asks
    (by norm_num : 0 < (10:ℕ)^7) nbr_self (nbr_size hA) nbr_symm hT
    (fun t h => targets hA (good t h))
  let C := P.image Subtype.val
  have hc (c) (h : c ∈ C) : Site c := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact (hA _).mp a.property
  refine ⟨C, fun c h => (hc c h).1, fun c h => (hc c h).2, ?_, ?_⟩
  · intro c h d h' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h'
    exact lt_of_not_ge (fun he => hsep a ha b hb
      (fun eq => hne (congrArg Subtype.val eq)) (mem_nbr.mpr he))
  · intro p v hp hv h1 h2 h3 h4
    obtain ⟨a, ha, hit⟩ := hh _ (cover p v hp hv ⟨h1, h2, h3, h4⟩)
    exact ⟨a.val, Finset.mem_image_of_mem _ ha, hit⟩

end OMA.R_wp_borromean_rings_R1

theorem OMA.solution : OMA.R_wp_borromean_rings_R1.H1 := OMA.R_wp_borromean_rings_R1.H1_holds
