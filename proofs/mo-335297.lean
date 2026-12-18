import OMAStatements.S_mo_335297
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_335297

theorem x5_two_le {α : Type*} [DecidableEq α] {s : Finset α} {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (h : s.card ≤ 1) : False :=
  hab (Finset.card_le_one.1 h a ha b hb)

theorem x5_fp_coface {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    {σ τ : Finset (Fin n)} (h : FormanPair K f σ τ) : τ ∈ cofaceExceptions K f σ := by
  obtain ⟨_, h2, h3, h4⟩ := h
  exact Finset.mem_filter.2 ⟨h2, h3, h4⟩

theorem x5_fp_face {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    {σ τ : Finset (Fin n)} (h : FormanPair K f σ τ) : σ ∈ faceExceptions K f τ := by
  obtain ⟨h1, _, h3, h4⟩ := h
  exact Finset.mem_filter.2 ⟨h1, h3, h4⟩

theorem x5_sdiff_single {n : Nat} {ρ σ : Finset (Fin n)} (h : IsFacet ρ σ) :
    ∃ a, a ∉ ρ ∧ σ = insert a ρ := by
  obtain ⟨hs, hc⟩ := h
  have : (σ \ ρ).card = 1 := by rw [Finset.card_sdiff_of_subset hs]; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 this
  have haσ : a ∈ σ \ ρ := by rw [ha]; exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_sdiff.1 haσ).2, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxρ : x ∈ ρ
    · exact Finset.mem_insert_of_mem hxρ
    · have : x ∈ σ \ ρ := Finset.mem_sdiff.2 ⟨hx, hxρ⟩
      rw [ha, Finset.mem_singleton] at this
      rw [this]; exact Finset.mem_insert_self _ _
  · intro hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (Finset.mem_sdiff.1 haσ).1
    · exact hs hx

theorem x5_excl {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    (hK : IsSimplicialComplex K) (hM : IsDiscreteMorse K f) {ρ σ τ : Finset (Fin n)}
    (h1 : FormanPair K f σ τ) (h2 : FormanPair K f ρ σ) : False := by
  obtain ⟨hσ, hτ, hστ, hf1⟩ := h1
  obtain ⟨hρ, -, hρσ, hf2⟩ := h2
  obtain ⟨a, ha, rfl⟩ := x5_sdiff_single hρσ
  obtain ⟨b, hb, rfl⟩ := x5_sdiff_single hστ
  have hbρ : b ∉ ρ := fun h => hb (Finset.mem_insert_of_mem h)
  have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
  set σ' := insert b ρ with hσ'
  have hsub : σ' ⊆ insert b (insert a ρ) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hσ'K : σ' ∈ K := hK.2 _ hτ _ hsub ⟨b, Finset.mem_insert_self _ _⟩
  have hne : σ' ≠ insert a ρ := by
    intro h; apply hb; rw [← h]; exact Finset.mem_insert_self _ _
  have c1 : σ'.card = ρ.card + 1 := Finset.card_insert_of_notMem hbρ
  have c2 : (insert a ρ).card = ρ.card + 1 := Finset.card_insert_of_notMem ha
  have c3 : (insert b (insert a ρ)).card = (insert a ρ).card + 1 := Finset.card_insert_of_notMem hb
  by_cases hc : f (insert b (insert a ρ)) ≤ f σ'
  · refine x5_two_le (s := faceExceptions K f (insert b (insert a ρ))) ?_ ?_ hne
      (hM _ hτ).2
    · exact Finset.mem_filter.2 ⟨hσ'K, ⟨hsub, by omega⟩, hc⟩
    · exact Finset.mem_filter.2 ⟨hσ, hστ, hf1⟩
  · refine x5_two_le (s := cofaceExceptions K f ρ) ?_ ?_ hne (hM _ hρ).1
    · exact Finset.mem_filter.2 ⟨hσ'K, ⟨Finset.subset_insert _ _, c1⟩, by omega⟩
    · exact Finset.mem_filter.2 ⟨hσ, hρσ, hf2⟩

theorem x5_part1 {n : Nat} (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int)
    (hK : IsSimplicialComplex K) (hM : IsDiscreteMorse K f) :
      (∀ σ ∈ K, (∀ τ, ¬ FormanPair K f σ τ) ∨ (∀ ρ, ¬ FormanPair K f ρ σ)) ∧
      (∀ σ τ1 τ2, FormanPair K f σ τ1 → FormanPair K f σ τ2 → τ1 = τ2) ∧
      (∀ σ1 σ2 τ, FormanPair K f σ1 τ → FormanPair K f σ2 τ → σ1 = σ2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ _
    by_contra hc
    push Not at hc
    obtain ⟨⟨τ, h1⟩, ⟨ρ, h2⟩⟩ := hc
    exact x5_excl hK hM h1 h2
  · intro σ τ1 τ2 h1 h2
    exact Finset.card_le_one.1 (hM σ h1.1).1 _ (x5_fp_coface h1) _ (x5_fp_coface h2)
  · intro σ1 σ2 τ h1 h2
    exact Finset.card_le_one.1 (hM τ h1.2.1).2 _ (x5_fp_face h1) _ (x5_fp_face h2)

theorem x5_vstep {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    (hM : IsDiscreteMorse K f) {σ σ' : Finset (Fin n)} (h : VStep K f σ σ') : f σ' < f σ := by
  obtain ⟨τ, hp, hσ'K, hf, hne⟩ := h
  by_contra hc
  push Not at hc
  have : f τ ≤ f σ' := le_trans hp.2.2.2 hc
  exact x5_two_le (s := faceExceptions K f τ) (Finset.mem_filter.2 ⟨hσ'K, hf, this⟩)
    (x5_fp_face hp) hne (hM τ hp.2.1).2

theorem x5_vpath {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    (hM : IsDiscreteMorse K f) {σ σ' : Finset (Fin n)} (h : VPath K f σ σ') : f σ' < f σ := by
  induction h with
  | single hs => exact x5_vstep hM hs
  | step hs _ ih => exact lt_trans ih (x5_vstep hM hs)


/-- symmetric pairing relation -/
def x5R {n : Nat} (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int)
    (σ τ : Finset (Fin n)) : Prop :=
  FormanPair K f σ τ ∨ FormanPair K f τ σ

theorem x5R_card {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    {σ τ : Finset (Fin n)} (h : x5R K f σ τ) : (σ.card % 2 = 1 ↔ τ.card % 2 = 0) := by
  rcases h with h | h
  · have := h.2.2.1.2; omega
  · have := h.2.2.1.2; omega

theorem x5R_unique {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    (hK : IsSimplicialComplex K) (hM : IsDiscreteMorse K f) {σ τ1 τ2 : Finset (Fin n)}
    (h1 : x5R K f σ τ1) (h2 : x5R K f σ τ2) : τ1 = τ2 := by
  obtain ⟨_, u1, u2⟩ := x5_part1 K f hK hM
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact u1 _ _ _ h1 h2
  · exact (x5_excl hK hM h1 h2).elim
  · exact (x5_excl hK hM h2 h1).elim
  · exact u2 _ _ _ h1 h2

/-- non-critical -/
def x5N {n : Nat} (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int) :
    Finset (Finset (Fin n)) :=
  K.filter (fun σ => ¬ ((cofaceExceptions K f σ).card = 0 ∧ (faceExceptions K f σ).card = 0))

theorem x5_memN {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    {σ : Finset (Fin n)} : σ ∈ x5N K f ↔ ∃ τ, x5R K f σ τ := by
  unfold x5N
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hσ, h⟩
    by_cases hc : (cofaceExceptions K f σ).card = 0
    · have : (faceExceptions K f σ).card ≠ 0 := fun h' => h ⟨hc, h'⟩
      obtain ⟨ρ, hρ⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero this)
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hρ
      exact ⟨ρ, Or.inr ⟨h1, hσ, h2, h3⟩⟩
    · obtain ⟨τ, hτ⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hc)
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hτ
      exact ⟨τ, Or.inl ⟨hσ, h1, h2, h3⟩⟩
  · rintro ⟨τ, h | h⟩
    · refine ⟨h.1, fun ⟨hc, _⟩ => ?_⟩
      rw [Finset.card_eq_zero] at hc
      have := x5_fp_coface h
      rw [hc] at this; simp at this
    · refine ⟨h.2.1, fun ⟨_, hc⟩ => ?_⟩
      rw [Finset.card_eq_zero] at hc
      have := x5_fp_face h
      rw [hc] at this; simp at this

theorem x5R_symm {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}
    {σ τ : Finset (Fin n)} (h : x5R K f σ τ) : x5R K f τ σ := h.symm

theorem x5_split {α : Type*} (s : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    ((s.filter q).card : Int) = (((s.filter p).filter q).card : Int) +
      (((s.filter (fun a => ¬ p a)).filter q).card : Int) := by
  rw [Finset.filter_comm, Finset.filter_comm (fun a => ¬ p a)]
  exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s.filter q) p).symm

theorem x5_N_balance {n : Nat} (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int)
    (hK : IsSimplicialComplex K) (hM : IsDiscreteMorse K f) :
    ((x5N K f).filter (fun σ => σ.card % 2 = 1)).card =
      ((x5N K f).filter (fun σ => σ.card % 2 = 0)).card := by
  have ex : ∀ σ ∈ (x5N K f).filter (fun σ => σ.card % 2 = 1), ∃ τ, x5R K f σ τ :=
    fun σ h => x5_memN.1 (Finset.mem_filter.1 h).1
  refine Finset.card_bij (fun σ h => Classical.choose (ex σ h)) ?_ ?_ ?_
  · intro σ h
    have hR := Classical.choose_spec (ex σ h)
    refine Finset.mem_filter.2 ⟨x5_memN.2 ⟨σ, x5R_symm hR⟩, ?_⟩
    exact (x5R_card hR).1 (Finset.mem_filter.1 h).2
  · intro σ1 h1 σ2 h2 he
    have r1 := Classical.choose_spec (ex σ1 h1)
    have r2 := Classical.choose_spec (ex σ2 h2)
    rw [he] at r1
    exact x5R_unique hK hM (x5R_symm r1) (x5R_symm r2)
  · intro τ hτ
    obtain ⟨σ, hR⟩ := x5_memN.1 (Finset.mem_filter.1 hτ).1
    have hσ : σ ∈ (x5N K f).filter (fun σ => σ.card % 2 = 1) := by
      refine Finset.mem_filter.2 ⟨x5_memN.2 ⟨τ, x5R_symm hR⟩, ?_⟩
      have := x5R_card (x5R_symm hR)
      have h0 := (Finset.mem_filter.1 hτ).2
      omega
    refine ⟨σ, hσ, ?_⟩
    exact x5R_unique hK hM (Classical.choose_spec (ex σ hσ)) (x5R_symm hR)

theorem x5_part3 {n : Nat} (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int)
    (hK : IsSimplicialComplex K) (hM : IsDiscreteMorse K f) :
    eulerChar (criticalSimplices K f) = eulerChar K := by
  have hb := x5_N_balance K f hK hM
  unfold eulerChar criticalSimplices
  rw [x5_split K (fun σ => (cofaceExceptions K f σ).card = 0 ∧ (faceExceptions K f σ).card = 0)
    (fun σ => σ.card % 2 = 1),
    x5_split K (fun σ => (cofaceExceptions K f σ).card = 0 ∧ (faceExceptions K f σ).card = 0)
    (fun σ => σ.card % 2 = 0)]
  unfold x5N at hb
  rw [hb]
  ring


theorem x5_mono_sub {n : Nat} (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int)
    (hK : IsSimplicialComplex K) (hf : IsMonotoneFiltration K f) :
    ∀ (m : Nat) (ρ τ : Finset (Fin n)), (τ \ ρ).card = m → τ ∈ K → ρ ⊆ τ → ρ.Nonempty →
      f ρ ≤ f τ := by
  intro m
  induction m with
  | zero =>
    intro ρ τ hm _ hs _
    have : τ ⊆ ρ := by
      intro x hx
      by_contra hc
      have : x ∈ τ \ ρ := Finset.mem_sdiff.2 ⟨hx, hc⟩
      rw [Finset.card_eq_zero.1 hm] at this
      simp at this
    rw [Finset.Subset.antisymm hs this]
  | succ m ih =>
    intro ρ τ hm hτ hs hne
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (τ \ ρ).card)
    obtain ⟨hbτ, hbρ⟩ := Finset.mem_sdiff.1 hb
    have hsub : insert b ρ ⊆ τ := Finset.insert_subset hbτ hs
    have hK1 : insert b ρ ∈ K := hK.2 _ hτ _ hsub ⟨b, Finset.mem_insert_self _ _⟩
    have hρK : ρ ∈ K := hK.2 _ hτ _ hs hne
    have h1 : f ρ ≤ f (insert b ρ) :=
      hf _ hρK _ hK1 ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hbρ⟩
    have hc : (τ \ insert b ρ).card = m := by
      have e1 := Finset.card_sdiff_of_subset hsub
      have e2 := Finset.card_sdiff_of_subset hs
      have e3 := Finset.card_insert_of_notMem hbρ
      omega
    exact le_trans h1 (ih _ _ hc hτ hsub ⟨b, Finset.mem_insert_self _ _⟩)

theorem x5_part4 {n : Nat} (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int)
    (hK : IsSimplicialComplex K) :
      (IsMonotoneFiltration K f → ∀ t : Int, IsSimplicialComplex (K.filter (fun σ => f σ ≤ t))) ∧
      (IsStrictlyMonotone K f → IsDiscreteMorse K f ∧ criticalSimplices K f = K) := by
  constructor
  · intro hf t
    refine ⟨fun σ hσ => hK.1 σ (Finset.mem_filter.1 hσ).1, ?_⟩
    intro τ hτ ρ hs hne
    obtain ⟨hτK, ht⟩ := Finset.mem_filter.1 hτ
    exact Finset.mem_filter.2 ⟨hK.2 _ hτK _ hs hne,
      le_trans (x5_mono_sub K f hK hf _ ρ τ rfl hτK hs hne) ht⟩
  · intro hf
    have c0 : ∀ σ ∈ K, (cofaceExceptions K f σ).card = 0 := by
      intro σ hσ
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hτ
      have := hf σ hσ τ h1 h2
      omega
    have c1 : ∀ σ ∈ K, (faceExceptions K f σ).card = 0 := by
      intro σ hσ
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hτ
      have := hf τ h1 σ hσ h2
      omega
    refine ⟨fun σ hσ => ⟨by rw [c0 σ hσ]; omega, by rw [c1 σ hσ]; omega⟩, ?_⟩
    unfold criticalSimplices
    exact Finset.filter_true_of_mem (fun σ hσ => ⟨c0 σ hσ, c1 σ hσ⟩)

theorem x5_foldl_mono {α : Type*} (l : List α) (g h : Int → α → Int)
    (hg : ∀ a b x, a ≤ b → g a x ≤ g b x) (hgh : ∀ a x, g a x ≤ h a x) :
    ∀ a b, a ≤ b → l.foldl g a ≤ l.foldl h b := by
  induction l with
  | nil => intro a b hab; exact hab
  | cons x xs ih =>
    intro a b hab
    exact ih _ _ (le_trans (hg _ _ _ hab) (hgh _ _))

theorem x5_foldl_const {α : Type*} (l : List α) (a : Int) :
    l.foldl (fun acc _ => acc) a = a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih a

theorem x5_inner_mono {n : Nat} (w : Fin n → Fin n → Int) (u : Fin n) (σ : Finset (Fin n)) :
    ∀ a b : Int, ∀ x : Fin n, a ≤ b →
      (fun acc2 v => if v ∈ σ then max acc2 (w u v) else acc2) a x ≤
      (fun acc2 v => if v ∈ σ then max acc2 (w u v) else acc2) b x := by
  intro a b x hab
  try simp only
  split_ifs
  · exact max_le_max hab le_rfl
  · exact hab

theorem x5_inner_le {n : Nat} (w : Fin n → Fin n → Int) (u : Fin n) {σ τ : Finset (Fin n)}
    (hs : σ ⊆ τ) : ∀ a : Int, ∀ x : Fin n,
      (fun acc2 v => if v ∈ σ then max acc2 (w u v) else acc2) a x ≤
      (fun acc2 v => if v ∈ τ then max acc2 (w u v) else acc2) a x := by
  intro a x
  try simp only
  by_cases h1 : x ∈ σ
  · rw [if_pos h1, if_pos (hs h1)]
  · rw [if_neg h1]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem x5_cw_mono {n : Nat} (w : Fin n → Fin n → Int) (base : Int) {σ τ : Finset (Fin n)}
    (hs : σ ⊆ τ) : cliqueWeight w base σ ≤ cliqueWeight w base τ := by
  unfold cliqueWeight
  apply x5_foldl_mono
  · intro a b x hab
    try simp only
    split_ifs
    · exact x5_foldl_mono _ _ _ (x5_inner_mono w x σ) (fun _ _ => le_rfl) _ _ hab
    · exact hab
  · intro a x
    try simp only
    by_cases h1 : x ∈ σ
    · rw [if_pos h1, if_pos (hs h1)]
      exact x5_foldl_mono _ _ _ (x5_inner_mono w x σ) (x5_inner_le w x hs) _ _ le_rfl
    · rw [if_neg h1]
      split_ifs
      · have := x5_foldl_mono (List.finRange n) (fun acc _ => acc)
          (fun acc2 v => if v ∈ τ then max acc2 (w x v) else acc2) (fun a b _ h => h)
          (fun a v => by
            try simp only
            split_ifs
            · exact le_max_left _ _
            · exact le_rfl) a a le_rfl
        rwa [x5_foldl_const] at this
      · exact le_rfl
  · exact le_rfl

theorem x5_mem_clique {n : Nat} (adj : Fin n → Fin n → Bool) (σ : Finset (Fin n)) :
    σ ∈ cliqueComplex adj ↔ σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → adj u v = true := by
  unfold cliqueComplex
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨Finset.mem_powerset.2 ?_, h⟩
    intro x _
    simp

theorem x5_part5 (n : Nat) (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → Int) (base : Int) :
      IsSimplicialComplex (cliqueComplex adj) ∧
      IsMonotoneFiltration (cliqueComplex adj) (cliqueWeight w base) := by
  refine ⟨⟨fun σ h => ((x5_mem_clique adj σ).1 h).1, ?_⟩, ?_⟩
  · intro τ hτ ρ hs hne
    have := (x5_mem_clique adj τ).1 hτ
    exact (x5_mem_clique adj ρ).2 ⟨hne, fun u hu v hv => this.2 u (hs hu) v (hs hv)⟩
  · intro σ _ τ _ h
    exact x5_cw_mono w base h.1

end OMA.S_mo_335297

namespace OMA.S_mo_335297

/-- filled triangle -/
def x5K : Finset (Finset (Fin 3)) := Finset.univ.filter (fun σ => σ.Nonempty)

/-- collapsing function -/
def x5fd (σ : Finset (Fin 3)) : Int :=
  if σ = {0} then 0 else if σ = {1} then 2 else if σ = {2} then 4 else
  if σ = {0, 1} then 1 else if σ = {0, 2} then 3 else if σ = {1, 2} then 6 else 5

theorem x5_part6 : ∃ (K : Finset (Finset (Fin 3))) (fStrict fDenoise : Finset (Fin 3) → Int),
      IsSimplicialComplex K ∧
      K.card = 7 ∧
      eulerChar K = 1 ∧
      IsDiscreteMorse K fStrict ∧
      IsDiscreteMorse K fDenoise ∧
      (criticalSimplices K fStrict).card = 7 ∧
      (criticalSimplices K fDenoise).card = 1 := by
  refine ⟨x5K, fun σ => (σ.card : Int), x5fd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsSimplicialComplex; decide
  · decide
  · decide
  · unfold IsDiscreteMorse; decide
  · unfold IsDiscreteMorse; decide
  · decide
  · decide

end OMA.S_mo_335297

open OMA.S_mo_335297 in
theorem OMA.solution : type_of% @OMA.S_mo_335297.main :=
  ⟨fun n K f hK hM => x5_part1 K f hK hM,
   fun n K f hK hM σ σ' h => ⟨x5_vpath hM h, fun he => by
      have := x5_vpath hM h; rw [he] at this; exact lt_irrefl _ this⟩,
   fun n K f hK hM => x5_part3 K f hK hM,
   fun n K f hK => x5_part4 K f hK,
   x5_part5,
   x5_part6⟩
