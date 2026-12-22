import OMAStatements.S_oeis_a402170

-- Reduction oeis-a402170.R3. Credit: @qtyan0721
-- AI assistance: Codex (GPT-6), following exploratory GPT-6.2 Sol runs.
-- Statement by @mradon1337. See @masmt555's R1 for an earlier reduction.
namespace OMA.R_oeis_a402170_R3
open Finset OMA.S_oeis_a402170

/-- Prefix estimate for the first six rows. Count distinct (row,source) pairs,
not edges. A target k is adjacent when its row value lies in the window
(z,z+m] with z = p i j - p n j taken as a signed difference. -/
def H1 : Prop :=
  ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
    let p := fun i k => S i k - 1
    ∀ m : ℕ, 0 < m → ∃ (T : ℕ) (C : Finset (ℕ × ℕ)),
      (∀ k ∈ Icc 1 T, ∀ i, 2 ≤ i → i < n → ∀ j < k,
        p i j < p n j + p i k → p n j + p i k ≤ p i j + m → (i,j) ∈ C) ∧
      C.card + 2*m < T

/-- Tail Hall deficit for higher rows. Only sources above level m count.
One more target than neighbours suffices, arbitrarily far out.
Different edges of the graph may have different shifts in [1,m]. -/
def H2 : Prop :=
  ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 7 ≤ n →
    let p := fun i k => S i k - 1
    ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ (K : Finset ℕ) (C : Finset (ℕ × ℕ)),
      (∀ k ∈ K, B ≤ k) ∧
      (∀ k ∈ K, ∀ i, 2 ≤ i → i < n → ∀ j < k, m < p n j →
        p i j < p n j + p i k → p n j + p i k ≤ p i j + m → (i,j) ∈ C) ∧
      C.card < K.card

-- The elementary facts about rows also occur in @masmt555's R1.
theorem positive {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (i k : ℕ) : 1 ≤ S i k := by
  by_cases hi : i = 0
  · simp [hi,h.2.1]
  by_cases hk : k = 0
  · simp [hk,h.1]
  exact (h.2.2 i k (by omega) (by omega)).1.1

theorem row_injective {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (i : ℕ) (hi : 0 < i) :
    Function.Injective (fun k => S i k - 1) := by
  have sep (a b : ℕ) (hab : a < b) : (S i a - 1) ≠ (S i b - 1) := by
    have hn := (h.2.2 i b hi (by omega)).1.2 0 hi a hab
    rw [h.2.1,h.2.1] at hn
    have := positive h i a
    have := positive h i b
    omega
  intro a b hab
  exact le_antisymm (le_of_not_gt fun e => sep b a e hab.symm)
    (le_of_not_gt fun e => sep a b e hab)

theorem earlier {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (n k w : ℕ) (hn : 0 < n)
    (hw : w < (S n k - 1)) :
    ∃ i < n, ∃ j < k, w + (S i j - 1) = (S n j - 1) + (S i k - 1) := by
  have hk : 1 ≤ k := by
    by_contra! hc
    have : k = 0 := by omega
    simp [this,h.1] at hw
  by_contra! hne
  have hle : S n k ≤ w+1 := by
    apply (h.2.2 n k hn hk).2
    refine ⟨by omega,?_⟩
    intro i hi j hj
    have he := hne i hi j hj
    have hA := positive h i j
    have hB := positive h i k
    have hC := positive h n j
    omega
  omega

theorem row_one {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (k : ℕ) : (S 1 k - 1) = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_trichotomy ((S 1 k - 1)) k with lt|eq|gt
    · have he := row_injective h 1 (by decide) (ih _ lt)
      omega
    · exact eq
    · obtain ⟨i,hi,j,hj,he⟩ := earlier h 1 k k (by decide) gt
      have : i=0 := by omega
      rw [ih j hj] at he
      simp [this,h.2.1] at he
      omega

/-- If w is missing, assign each target a tag (i,j). Row 0 tags the
small target values. All other tags are genuine earlier witnesses. -/
theorem tags (p : ℕ → ℕ → ℕ) (n w : ℕ) (hn : 0 < n)
    (h0 : ∀ k, p 0 k = 0) (hinj : ∀ i, 0 < i → Function.Injective (p i))
    (hmex : ∀ k, w < p n k → ∃ i < n, ∃ j < k, w + p i j = p n j + p i k)
    (hmiss : ∀ j, p n j ≠ w) :
    ∃ i j : ℕ → ℕ, (∀ k, (i k = 0 ∧ j k = k ∧ p n (j k) < w) ∨
      (0 < i k ∧ i k < n ∧ j k < k ∧ w + p (i k) (j k) = p n (j k) + p (i k) k)) ∧
      Function.Injective (fun k => (i k,p n (j k))) := by
  classical
  have assign : ∀ k : ℕ, ∃ i j : ℕ,
      (i = 0 ∧ j = k ∧ p n j < w) ∨
      (0 < i ∧ i < n ∧ j < k ∧ w + p i j = p n j + p i k) := by
    intro k
    rcases lt_or_gt_of_ne (hmiss k) with h|h
    · exact ⟨0,k,Or.inl ⟨rfl,rfl,h⟩⟩
    obtain ⟨i,hi,j,hj,he⟩ := hmex k h
    have ip : 0 < i := by
      by_contra! z
      have : i = 0 := by omega
      rw [this,h0,h0] at he
      have := hmiss j
      omega
    exact ⟨i,j,Or.inr ⟨ip,hi,hj,he⟩⟩
  choose i j ha using assign
  refine ⟨i,j,ha,?_⟩
  intro a b eq
  have hi : i a = i b := congrArg Prod.fst eq
  have hj : j a = j b := hinj n hn (congrArg Prod.snd eq)
  have e := ha a
  rw [hi,hj] at e
  rcases e with e|e <;> rcases ha b with h|h
  · omega
  · omega
  · omega
  · apply hinj (i b) h.1
    omega

/-- The preimage of finitely many tags is bounded. -/
theorem escape (f : ℕ → ℕ × ℕ) (hf : Function.Injective f) (D : Finset (ℕ × ℕ)) :
    ∃ B : ℕ, ∀ k, B ≤ k → f k ∉ D := by
  classical
  refine ⟨D.sup (Function.invFun f) + 1,?_⟩
  intro k hk h
  have he := le_sup (f := Function.invFun f) h
  rw [Function.leftInverse_invFun hf k] at he
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402170.main := by
  classical
  intro low high S h n hn
  refine ⟨row_injective h n hn,?_⟩
  intro w
  let p := fun i k => S i k - 1
  change ∃ k, p n k = w
  by_contra! miss
  have hw : 0 < w := by
    have hz := miss 0
    simp only [p,h.1] at hz
    omega
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    have he : n = 1 := by omega
    exact miss w (by rw [he]; exact row_one h w)
  obtain ⟨i,j,ha,hf⟩ := tags p n w hn (fun k => by simp [p,h.2.1])
    (row_injective h) (fun k => earlier h n k w hn) miss
  have small (k : ℕ) (hk : i k < 2) : p n (j k) < w := by
    rcases ha k with e|e
    · exact e.2.2
    have hi : i k = 1 := by omega
    have h1 : ∀ t, p 1 t = t := row_one h
    rw [hi,h1,h1] at e
    omega
  have edge (k : ℕ) (hk : 2 ≤ i k) : i k < n ∧ j k < k ∧
      p (i k) (j k) < p n (j k) + p (i k) k ∧
      p n (j k) + p (i k) k ≤ p (i k) (j k) + w := by
    rcases ha k with e|e <;> omega
  have inj : Function.Injective (fun k => (i k,j k)) := by
    intro a b e
    apply hf
    exact congrArg (fun x : ℕ × ℕ => (x.1,p n x.2)) e
  by_cases hn6 : n ≤ 6
  · obtain ⟨T,C,hc,ht⟩ := low S h n hn2 hn6 w hw
    let K := Icc 1 T
    let A := K.filter fun k => 2 ≤ i k
    have big : A.card ≤ C.card := by
      apply card_le_card_of_injOn (fun k => (i k,j k)) _ inj.injOn
      intro k hk
      obtain ⟨hk',hi⟩ := mem_filter.mp hk
      obtain ⟨u,v,x,y⟩ := edge k hi
      exact hc k hk' (i k) hi u (j k) v x y
    have rest : (K \ A).card ≤ (range 2 ×ˢ range w).card := by
      apply card_le_card_of_injOn (fun k => (i k,p n (j k))) _ hf.injOn
      intro k hk
      obtain ⟨a,b⟩ := mem_sdiff.mp hk
      have hi : i k < 2 := lt_of_not_ge fun he => b (mem_filter.mpr ⟨a,he⟩)
      exact mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr (small k hi)⟩
    rw [card_product,card_range,card_range,
      card_sdiff_of_subset (show A ⊆ K from filter_subset _ _)] at rest
    have kt : K.card = T := by simp [K,Nat.card_Icc]
    omega
  · obtain ⟨B,hb⟩ := escape _ hf (range n ×ˢ range (w+1))
    obtain ⟨K,C,hk,hc,ht⟩ := high S h n (by omega) w hw B
    apply ht.not_ge
    apply card_le_card_of_injOn (fun k => (i k,j k)) _ inj.injOn
    intro k hmem
    have hi : i k < n := by rcases ha k with e|e <;> omega
    have hj : w < p n (j k) := by
      by_contra! le
      exact hb k (hk k hmem) (mem_product.mpr
        ⟨mem_range.mpr hi,mem_range.mpr (Nat.lt_succ_of_le le)⟩)
    have h2 : 2 ≤ i k := le_of_not_gt fun lt => hj.asymm (small k lt)
    obtain ⟨_,v,x,y⟩ := edge k h2
    exact hc k hmem (i k) h2 hi (j k) v hj x y

end OMA.R_oeis_a402170_R3
