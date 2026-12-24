import OMAStatements.S_kourovka_19_6a_upper_near_frattini

open OMA.S_kourovka_19_6a_upper_near_frattini
open Monoid Monoid.PushoutI Subgroup
universe u

/-!
# Upper near Frattini subgroups of amalgams

The proof uses left actions. For a product of syllables, the rightmost
syllable acts first. If containment fails, we construct an element x of the
intersection and an infinite-index subgroup K containing one factor and
the conjugate by x of the other. Thus adjoining x to K generates the group.

The construction is independent of finite generation. We first exclude
such a pair for finite factors, then use that case to rule out any finite
coset action that could prevent the maximality argument in general.
-/

namespace Near

variable {G D : Type u} [Group G] [Group D]

lemma maximalAvoid (K : Subgroup G) {x : G} (hx : x ∉ K) :
    ∃ L : Subgroup G, K ≤ L ∧ Maximal (fun M : Subgroup G => x ∉ M) L := by
  refine zorn_le_nonempty₀ {M : Subgroup G | x ∉ M} ?_ K hx
  intro c hc h y hy
  refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
  change x ∉ sSup c
  rw [mem_sSup_of_directedOn ⟨y, hy⟩ h.directedOn]
  rintro ⟨L, hL, hxL⟩
  exact hc hL hxL

lemma normalStep [Group.IsNilpotent G] (K : Subgroup G) (hk : K ≠ ⊤) :
    ∃ x : G, x ∉ K ∧ x ∈ normalizer K := by
  have h := Group.normalizerCondition_of_isNilpotent K (lt_top_iff_ne_top.mpr hk)
  by_contra! he
  exact h.not_ge fun x hx => by by_contra hn; exact he x hn hx

/-- The normalizer strictly enlarges a maximal subgroup avoiding x,
so the normalizer contains x. -/
lemma stepSubgroup [Group.IsNilpotent G] (K : Subgroup G) {x : G} (hx : x ∉ K) :
    ∃ L : Subgroup G, K ≤ L ∧ x ∉ L ∧ x ∈ normalizer L := by
  obtain ⟨L, hKL, hL⟩ := maximalAvoid K hx
  obtain ⟨y, hy, hy'⟩ := normalStep L (fun e => hL.1 (e.symm ▸ mem_top x))
  exact ⟨L, hKL, hL.1, by
    by_contra h
    exact hy (hL.2 h le_normalizer hy')⟩

lemma upper_map (f : G →* D) (hf : Function.Surjective f) {x : G} (hx : x ∈ upperNear G) :
    f x ∈ upperNear D := by
  apply Subgroup.mem_sInf.mpr
  intro L hL
  change Maximal (fun M : Subgroup D => Infinite (D ⧸ M)) L at hL
  refine Subgroup.mem_sInf.mp hx (L.comap f) ⟨?_, ?_⟩
  · change Infinite (G ⧸ L.comap f)
    rw [← index_eq_zero_iff_infinite, index_comap_of_surjective _ hf]
    exact index_eq_zero_iff_infinite.mpr hL.1
  intro M hM hle
  have hm : f.ker ≤ M := le_trans (fun g hg => show f g ∈ L from
    (MonoidHom.mem_ker.mp hg).symm ▸ L.one_mem) hle
  have hi : Infinite (D ⧸ M.map f) := by
    rw [← index_eq_zero_iff_infinite, ← index_comap_of_surjective _ hf,
        comap_map_eq_self hm, index_eq_zero_iff_infinite]
    exact hM
  have h' := map_mono (f := f) hle
  rw [map_comap_eq_self_of_surjective hf] at h'
  exact map_le_iff_le_comap.mp (hL.2 hi h')

lemma upper_conj {x : G} (hx : x ∈ upperNear G) (g : G) :
    g * x * g⁻¹ ∈ upperNear G :=
  upper_map (MulAut.conj g).toMonoidHom (MulAut.conj g).surjective hx

/-- Schreier's lemma ensures that a chain with finite-index union
would contain its own union. -/
lemma fg_extend [Group.FG G] (K : Subgroup G) (hk : Infinite (G ⧸ K)) :
    ∃ L : Subgroup G, K ≤ L ∧ Maximal (fun M : Subgroup G => Infinite (G ⧸ M)) L := by
  refine zorn_le_nonempty₀ {M : Subgroup G | Infinite (G ⧸ M)} ?_ K hk
  intro c hc h y hy
  refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
  change Infinite (G ⧸ sSup c)
  by_contra hf
  have : (sSup c).FiniteIndex :=
    finiteIndex_iff.mpr (mt index_eq_zero_iff_infinite.mp hf)
  obtain ⟨s, hs, hsf⟩ := (sSup c).fg_iff.mp ((Group.fg_iff_subgroup_fg _).mp
    (Subgroup.fg_of_index_ne_zero (sSup c)))
  have aux : ∀ t : Set G, t.Finite → t ⊆ (↑(sSup c) : Set G) → ∃ L ∈ c, t ⊆ (L : Set G) := by
    intro t ht
    induction t, ht using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨y, hy, Set.empty_subset _⟩
    | @insert a t _ _ ih =>
      intro hsub
      obtain ⟨ha, ht⟩ := Set.insert_subset_iff.mp hsub
      obtain ⟨M, hM, hm⟩ := (mem_sSup_of_directedOn ⟨y, hy⟩ h.directedOn).mp ha
      obtain ⟨N, hN, hn⟩ := ih ht
      obtain ⟨L, hL, lm, ln⟩ := h.directedOn M hM N hN
      exact ⟨L, hL, Set.insert_subset_iff.mpr ⟨lm hm, fun _ hx => ln (hn hx)⟩⟩
  obtain ⟨L, hL, hl⟩ := aux s hsf ((Subgroup.closure_le _).mp hs.le)
  have he : sSup c = L := le_antisymm (hs ▸ (Subgroup.closure_le _).mpr hl) (le_sSup hL)
  exact hf (he.symm ▸ (show Infinite (G ⧸ L) from hc hL))

variable {F : Bool → Type u} [∀ i, Group (F i)] {H : Type u} [Group H]
  {φ : ∀ i, H →* F i}

abbrev inc (φ : ∀ i, H →* F i) (i : Bool) : F i →* PushoutI φ := PushoutI.of i

lemma flip {i j : Bool} (h : i ≠ j) : i = !j := by cases i <;> cases j <;> simp_all

lemma outside (h : ∀ i, (φ i).range ≠ ⊤) (i : Bool) : ∃ a : F i, a ∉ (φ i).range := by
  by_contra! hn
  exact h i (eq_top_iff.mpr fun a _ => hn a)

lemma generate (M : Subgroup (PushoutI φ)) (h : ∀ i a, inc φ i a ∈ M) :
    M = ⊤ := by
  apply eq_top_iff.mpr
  intro x hx
  clear hx
  induction x using PushoutI.induction_on with
  | of i a => exact h i a
  | base y => rw [← of_apply_eq_base φ false]; exact h _ _
  | mul _ _ ha hb => exact M.mul_mem ha hb

/-- Nonempty alternating products, indexed by the first and last factor. -/
inductive Path (φ : ∀ i, H →* F i) : Bool → Bool → PushoutI φ → Prop
  | one {i : Bool} {a : F i} (ha : a ∉ (φ i).range) : Path φ i i (inc φ i a)
  | step {i j k : Bool} {a : F i} {x : PushoutI φ}
      (ha : a ∉ (φ i).range) (h : i ≠ j) (p : Path φ j k x) :
      Path φ i k (inc φ i a * x)

variable {i j k l : Bool} {x y : PushoutI φ}

lemma Path.join (p : Path φ i j x) (q : Path φ k l y) (h : j ≠ k) :
    Path φ i l (x * y) := by
  induction p with
  | one ha => exact .step ha h q
  | step ha hn _ ih => rw [mul_assoc]; exact .step ha hn (ih h)

lemma Path.rev (p : Path φ i j x) : Path φ j i x⁻¹ := by
  induction p with
  | one ha => rw [← map_inv]; exact .one (mt inv_mem_iff.mp ha)
  | step ha hn _ ih =>
    rw [mul_inv_rev, ← map_inv]
    exact ih.join (.one (mt inv_mem_iff.mp ha)) hn.symm

lemma Path.left (p : Path φ i j x) {a : F i} (ha : a ∈ (φ i).range) :
    Path φ i j (inc φ i a * x) := by
  cases p with
  | one hb =>
    rw [← map_mul]
    exact .one (mt (mul_mem_cancel_left ha).mp hb)
  | step hb hn p =>
    rw [← mul_assoc, ← map_mul]
    exact .step (mt (mul_mem_cancel_left ha).mp hb) hn p

lemma pathExists (inj : ∀ i, Function.Injective (φ i)) (hx : x ∉ (base φ).range) :
    ∃ i j, Path φ i j x := by
  classical
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ inj
  suffices ∀ w : NormalWord d, w.prod ∈ (base φ).range ∨
      ∃ i j, w.fstIdx = some i ∧ Path φ i j w.prod by
    have he : (NormalWord.equiv (d := d) x).prod = x :=
      (NormalWord.equiv (d := d)).left_inv x
    have h := this (NormalWord.equiv (d := d) x)
    rw [he] at h
    obtain ⟨i, j, _, hp⟩ := h.resolve_left hx
    exact ⟨i, j, hp⟩
  intro w
  induction w using NormalWord.consRecOn with
  | empty => left; rw [NormalWord.prod_empty]; exact one_mem _
  | base a w _ ih =>
    rw [NormalWord.prod_smul]
    rcases ih with h | ⟨i, j, hi, p⟩
    · exact Or.inl (mul_mem (show base φ a ∈ (base φ).range from ⟨a, rfl⟩) h)
    · refine Or.inr ⟨i, j, hi, ?_⟩
      rw [← of_apply_eq_base φ i]
      exact p.left ⟨a, rfl⟩
  | cons i a w hn _ ha _ ih =>
    rw [NormalWord.prod_cons]
    right
    rcases ih with ⟨b, hb⟩ | ⟨j, k, hj, p⟩
    · refine ⟨i, i, rfl, ?_⟩
      rw [← hb, ← of_apply_eq_base φ i, ← map_mul]
      exact .one (mt (mul_mem_cancel_right (show φ i b ∈ (φ i).range from ⟨b, rfl⟩)).mp ha)
    · exact ⟨i, k, rfl, .step ha (by rintro rfl; exact hn hj) p⟩

lemma Path.nonbase (p : Path φ i j x) (inj : ∀ i, Function.Injective (φ i)) :
    x ∉ (base φ).range := by
  classical
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ inj
  have hw : ∃ w : NormalWord d, w.prod = x ∧ w.fstIdx = some i := by
    induction p with
    | @one i a ha =>
      have he : (NormalWord.empty : NormalWord d).fstIdx ≠ some i := by
        change none ≠ some i
        simp
      refine ⟨NormalWord.cons a .empty he ha, ?_, rfl⟩
      rw [NormalWord.prod_cons, NormalWord.prod_empty, mul_one]
    | step ha hn p ih =>
      obtain ⟨w, hw, he⟩ := ih
      exact ⟨NormalWord.cons _ w (by rw [he]; exact mt Option.some.inj hn.symm) ha,
        by rw [NormalWord.prod_cons, hw], rfl⟩
  obtain ⟨w, rfl, he⟩ := hw
  rintro ⟨h, hg⟩
  have eq : (h • (NormalWord.empty : NormalWord d)) = w := by
    apply NormalWord.prod_injective
    rw [NormalWord.prod_base_smul, NormalWord.prod_empty, mul_one, hg]
  rw [← eq] at he
  contradiction

lemma extra {K : Subgroup G} (ht : K.index ≠ 2) {a : G} (ha : a ∉ K) :
    ∃ c : G, c ∉ K ∧ c * a ∉ K := by
  by_contra! hn
  exact ht ((index_eq_two_iff_exists_notMem_and).mpr
    ⟨a, ha, fun c => or_iff_not_imp_right.mpr (hn c)⟩)

lemma Path.wrap (p : Path φ i i x) {a : F j} (ha : a ∉ (φ j).range) (hn : j ≠ i) :
    Path φ j j (inc φ j a * x * (inc φ j a)⁻¹) :=
  (Path.step ha hn p).join (Path.one ha).rev hn.symm

lemma endsTogether (pr : ∀ i, (φ i).range ≠ ⊤) (ht : (φ i).range.index ≠ 2)
    (p : Path φ j k x) (hx : x ∈ upperNear (PushoutI φ)) :
    ∃ y ∈ upperNear (PushoutI φ), Path φ i i y := by
  have aux : ∀ {j} {z : PushoutI φ}, Path φ i j z → z ∈ upperNear (PushoutI φ) →
      ∃ y ∈ upperNear (PushoutI φ), Path φ i i y := by
    intro j z q hz
    by_cases e : i = j
    · subst j; exact ⟨_, hz, q⟩
    cases q with
    | one => contradiction
    | @step i' m j a w ha hn r =>
      obtain ⟨c, hc, hca⟩ := extra ht ha
      refine ⟨_, upper_conj hz (inc φ _ c), ?_⟩
      rw [← mul_assoc (inc φ _ c) (inc φ _ a), ← map_mul]
      exact (Path.step hca hn r).join (Path.one hc).rev (Ne.symm e)
  by_cases h : j = i
  · subst j; exact aux p hx
  by_cases h' : k = i
  · subst k; exact aux p.rev (inv_mem hx)
  have e : j = k := (flip h).trans (flip h').symm
  subst k
  obtain ⟨a, ha⟩ := outside pr i
  exact ⟨_, upper_conj hx (inc φ i a), p.wrap ha (Ne.symm h)⟩

/-- Choose factor i with at least three cosets. Conjugating a word with
both ends in i by a syllable of the other factor gives a word y.
For a normalizer element a outside the base, the product a y a⁻¹ y is reduced. -/
lemma specialPath [∀ i, Group.IsNilpotent (F i)]
    (inj : ∀ i, Function.Injective (φ i)) (pr : ∀ i, (φ i).range ≠ ⊤)
    (ht : (φ i).range.index ≠ 2)
    (bad : ¬ upperNear (PushoutI φ) ≤ (base φ).range) :
    ∃ (a : F i) (w : PushoutI φ), a ∉ (φ i).range ∧ a ∈ normalizer (φ i).range ∧
      Path φ (!i) (!i) w ∧ inc φ i a * w ∈ upperNear (PushoutI φ) := by
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp bad
  obtain ⟨j, k, p⟩ := pathExists inj hn
  obtain ⟨z, hz, q⟩ := endsTogether pr ht p hx
  obtain ⟨b, hb⟩ := outside pr (!i)
  have ne : (!i) ≠ i := by simp
  have r := q.wrap hb ne
  have hy := upper_conj hz (inc φ _ b)
  obtain ⟨a, ha, ha'⟩ := normalStep _ (pr i)
  refine ⟨a, _, ha, ha', (r.join (Path.one ha).rev ne).join r ne.symm, ?_⟩
  rw [← mul_assoc, ← mul_assoc (inc φ i a)]
  exact mul_mem (upper_conj hy (inc φ _ a)) hy

/-! ## When both indices are two -/

/-- If powers of t represent all cosets without repetition, every strictly
larger subgroup makes the coset sequence periodic. -/
lemma cyclicCover (K : Subgroup G) (t : G)
    (cover : ∀ g : G, ∃ n : ℤ, ∃ k ∈ K, g = t ^ n * k)
    (free : ∀ n : ℕ, 0 < n → t ^ n ∉ K) :
    Maximal (fun M : Subgroup G => Infinite (G ⧸ M)) K := by
  constructor
  · change Infinite (G ⧸ K)
    rw [← index_eq_zero_iff_infinite]
    by_contra hn
    obtain ⟨n, h, _, hm⟩ := K.exists_pow_mem_of_index_ne_zero hn t
    exact free n h hm
  intro L hL hle
  by_contra h
  obtain ⟨g, hg, hg'⟩ := Set.not_subset.mp h
  obtain ⟨m, k, hk, rfl⟩ := cover g
  have hn : m ≠ 0 := by rintro rfl; simp [hk] at hg'
  have ht := (L.mul_mem_cancel_right (hle hk)).mp hg
  let r := Set.Ico (0 : ℤ) |m|
  have hr : r.Finite := Set.finite_Ico _ _
  have all : Set.univ ⊆ (fun n : ℤ => (↑(t ^ n) : G ⧸ L)) '' r := by
    intro z _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨n, k, hk, rfl⟩ := cover g
    refine ⟨n % m, ⟨Int.emod_nonneg n hn, Int.emod_lt_abs n hn⟩, ?_⟩
    rw [QuotientGroup.mk_mul_of_mem _ (hle hk), QuotientGroup.eq, ← zpow_neg, ← zpow_add]
    rw [show -(n % m) + n = m * (n / m) by
      have := Int.emod_add_mul_ediv n m
      omega, zpow_mul]
    exact L.zpow_mem ht _
  exact (Set.infinite_univ (α := G ⧸ L)) ((hr.image _).subset all)

lemma twoRewrite {K : Subgroup G} (ht : K.index = 2) {a : G} (ha : a ∉ K) (b : G) :
    b ∈ K ∨ ∃ k ∈ K, b = a * k := by
  by_cases hb : b ∈ K
  · exact Or.inl hb
  exact Or.inr ⟨a⁻¹ * b, (mul_mem_iff_of_index_two ht).mpr (by simp [ha, hb]), by group⟩

lemma fromBase (i : Bool) {a : F i} (ha : a ∈ (φ i).range) :
    inc φ i a ∈ (base φ).range := by
  obtain ⟨h, rfl⟩ := ha
  exact ⟨h, (of_apply_eq_base φ i h).symm⟩

/-- Right multiplication by any syllable preserves the two forms
tⁿ h and tⁿ a⁻¹ h, where t = b a and h belongs to the base. -/
lemma twoCover (ht : ∀ i, (φ i).range.index = 2)
    {a : F i} {b : F j} (ha : a ∉ (φ i).range) (hb : b ∉ (φ j).range)
    (ne : i ≠ j) (g : PushoutI φ) :
    ∃ n : ℤ, ∃ k ∈ (inc φ i).range, g = (inc φ j b * inc φ i a) ^ n * k := by
  let A := inc φ i a
  let B := inc φ j b
  let t := B * A
  let R := fun z : PushoutI φ => ∃ (n : ℤ) (h : H),
    z = t ^ n * base φ h ∨ z = t ^ n * A⁻¹ * base φ h
  have step : ∀ l (c : F l) z, R z → R (z * inc φ l c) := by
    rintro l c z ⟨n, h, hz⟩
    have aux : ∀ {l} (c : F l) {a : F l}, a ∉ (φ l).range →
        (∃ k, base φ h * inc φ l c = base φ k) ∨
        ∃ k, base φ h * inc φ l c = inc φ l a * base φ k := by
      intro l c a had
      rw [← of_apply_eq_base φ l, ← map_mul]
      rcases twoRewrite (ht l) had (φ l h * c) with ⟨k, hk⟩ | ⟨_, ⟨k, rfl⟩, hk⟩
      · exact Or.inl ⟨k, by rw [← hk, of_apply_eq_base]⟩
      · exact Or.inr ⟨k, by rw [hk, map_mul, of_apply_eq_base]⟩
    have keep : (∃ k, base φ h * inc φ l c = base φ k) → R (z * inc φ l c) := by
      rintro ⟨k, hk⟩
      refine ⟨n, k, ?_⟩
      rcases hz with rfl|rfl
      · exact Or.inl (by rw [mul_assoc, hk])
      · exact Or.inr (by rw [mul_assoc, hk])
    by_cases e : l = i
    · subst l
      rcases hz with rfl|rfl
      · rcases aux c (mt inv_mem_iff.mp ha) with q | ⟨k, hk⟩
        · exact keep q
        exact ⟨n, k, Or.inr (by rw [mul_assoc, hk, map_inv, ← mul_assoc])⟩
      · rcases aux c ha with q | ⟨k, hk⟩
        · exact keep q
        exact ⟨n, k, Or.inl (by rw [mul_assoc, hk]; unfold A; group)⟩
    have el : l = j := (flip e).trans (flip ne.symm).symm
    subst l
    rcases hz with rfl|rfl
    · rcases aux c hb with q | ⟨k, hk⟩
      · exact keep q
      refine ⟨n+1, k, Or.inr ?_⟩
      rw [mul_assoc, hk, zpow_add, zpow_one]
      unfold t B
      group
    · rcases aux c (mt inv_mem_iff.mp hb) with q | ⟨k, hk⟩
      · exact keep q
      refine ⟨n-1, k, Or.inl ?_⟩
      rw [mul_assoc, hk, map_inv, zpow_sub, zpow_one]
      unfold t B
      group
  have act : ∀ z, R z → R (z * g) := by
    induction g using PushoutI.induction_on with
    | of l c => exact step l c
    | base h => rw [← of_apply_eq_base φ i]; exact step i _
    | mul _ _ ih ik => intro z hz; rw [← mul_assoc]; exact ik _ (ih z hz)
  have hg := act 1 ⟨0, 1, Or.inl (by simp)⟩
  rw [one_mul] at hg
  obtain ⟨n, h, e⟩ := hg
  have hh : base φ h ∈ (inc φ i).range := ⟨_, of_apply_eq_base φ i h⟩
  rcases e with e|e
  · exact ⟨n, _, hh, e⟩
  · exact ⟨n, _, mul_mem (inv_mem (show A ∈ (inc φ i).range from ⟨a, rfl⟩)) hh,
      by rw [e, mul_assoc]⟩

lemma Path.powers (p : Path φ i j x) (ne : i ≠ j) (n : ℕ) (hn : 0 < n) :
    Path φ i j (x ^ n) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n; simpa using p
    · rw [pow_succ]; exact (ih h).join p ne.symm

lemma bothTwo (inj : ∀ i, Function.Injective (φ i)) (pr : ∀ i, (φ i).range ≠ ⊤)
    (ht : ∀ i, (φ i).range.index = 2) :
    upperNear (PushoutI φ) ≤ (base φ).range := by
  have aux : ∀ i, upperNear (PushoutI φ) ≤ (inc φ i).range := by
    intro i
    obtain ⟨a, ha⟩ := outside pr i
    obtain ⟨b, hb⟩ := outside pr (!i)
    have ne : i ≠ (!i) := by simp
    refine sInf_le (show Maximal (fun M : Subgroup (PushoutI φ) =>
      Infinite (PushoutI φ ⧸ M)) (inc φ i).range from
      cyclicCover _ _ (twoCover ht ha hb ne) ?_)
    rintro n hn ⟨c, hc⟩
    have p := Path.step hb ne.symm (Path.one ha)
    rcases twoRewrite (ht i) (mt inv_mem_iff.mp ha) c with h|⟨k, hk, eq⟩
    · exact (p.powers ne.symm n hn).nonbase inj (hc ▸ fromBase i h)
    · have h : c * a⁻¹ ∈ (φ i).range :=
        (mul_mem_iff_of_index_two (ht i)).mpr (by simp [eq, mul_mem_cancel_right hk, ha])
      have hm := fromBase i h
      rw [map_mul, map_inv, hc] at hm
      cases n with
      | zero => contradiction
      | succ n =>
        rw [pow_succ, mul_assoc, mul_inv_cancel_right] at hm
        rcases Nat.eq_zero_or_pos n with e|e
        · subst n; rw [pow_zero, one_mul] at hm; exact (Path.one hb).nonbase inj hm
        · exact ((p.powers ne.symm n e).join (Path.one hb) ne).nonbase inj hm
  rw [← inf_of_range_eq_base_range inj (show false ≠ true by decide)]
  exact le_inf (aux _) (aux _)

/-! ## Gluing permutation actions -/

open Equiv

abbrev Rep (φ : ∀ i, H →* F i) (X : Type u) := PushoutI φ →* Perm X

variable {X Y : Type u}

/-- A point fixed by one factor. -/
def Fixed (r : Rep φ X) (i : Bool) (q : X) := ∀ a, r (inc φ i a) q = q

def Anchored (r : Rep φ X) (q : X) := ∀ h, r (base φ h) q = q

lemma Fixed.anchor {r : Rep φ X} {q : X} (h : Fixed r i q) : Anchored r q := by
  intro a
  rw [← of_apply_eq_base φ i]
  exact h _

def sumRep (r : Rep φ X) (s : Rep φ Y) : Rep φ (X ⊕ Y) :=
  (Perm.sumCongrHom X Y).comp (r.prod s)

lemma swap_comm [DecidableEq X] (p : Perm X) {u v : X} (hu : p u = u) (hv : p v = v) :
    MulAut.conj (swap u v) p = p := by
  have he := Equiv.mul_swap_eq_swap_mul p u v
  rw [hu, hv] at he
  rw [MulAut.conj_apply, ← he, mul_inv_cancel_right]

lemma twist (r : Rep φ X) (d : Bool → Perm X)
    (hd : ∀ k h, MulAut.conj (d k) (r (base φ h)) = r (base φ h)) :
    ∃ t : Rep φ X, ∀ k a z, t (inc φ k a) (d k z) = d k (r (inc φ k a) z) := by
  let f := fun k => (MulAut.conj (d k)).toMonoidHom.comp (r.comp (inc φ k))
  have hf : ∀ k, (f k).comp (φ k) = r.comp (base φ) := by
    intro k
    ext h : 1
    change MulAut.conj (d k) (r (PushoutI.of k (φ k h))) = r (base φ h)
    rw [of_apply_eq_base]
    exact hd k h
  refine ⟨PushoutI.lift f _ hf, ?_⟩
  intro k a z
  unfold inc
  rw [lift_of]
  change (MulAut.conj (d k) (r (PushoutI.of k a))) _ = _
  simp [MulAut.conj_apply]

/-- Transitions retained after exchanging points at the two ends of one step. -/
def Away (s : Rep φ Y) (i : Bool) (u v : Y) (k : Bool) (a : F k) (z : Y) :=
  k = i ∨ (z ≠ u ∧ z ≠ v ∧ s (inc φ k a) z ≠ u ∧ s (inc φ k a) z ≠ v)

/-- Adjoin a disjoint copy of Y and one extra fixed point. For factor i,
exchange the old endpoint q with the start u of the new step. For the
other factor, exchange v with the extra point. All exchanged points are
fixed by the base, so the two modified actions agree on the base. -/
lemma attach (r : Rep φ X) (s : Rep φ Y) {q : X} {u v : Y} (hq : Fixed r i q)
    (hu : Anchored s u) (hv : Anchored s v) (ne : u ≠ v) :
    ∃ (Z : Type u) (t : Rep φ Z) (f : X → Z) (e : Y → Z),
      Function.Injective e ∧ e u = f q ∧ (∀ z, f z ≠ e v) ∧ Fixed t (!i) (e v) ∧
      (∀ k a z, (k ≠ i ∨ (z ≠ q ∧ r (inc φ k a) z ≠ q)) →
        t (inc φ k a) (f z) = f (r (inc φ k a) z)) ∧
      (∀ k a z, Away s i u v k a z → t (inc φ k a) (e z) = e (s (inc φ k a) z)) := by
  classical
  let Z := X ⊕ (Y ⊕ PUnit.{u+1})
  let f : X → Z := Sum.inl
  let g : Y → Z := fun z => Sum.inr (Sum.inl z)
  let w : Z := Sum.inr (Sum.inr PUnit.unit)
  let R : Rep φ Z := sumRep r (sumRep s 1)
  have rf : ∀ x z, R x (f z) = f (r x z) := fun _ _ => rfl
  have rg : ∀ x z, R x (g z) = g (s x z) := fun _ _ => rfl
  have rw' : ∀ x, R x w = w := fun _ => rfl
  let d := fun k : Bool => if k = i then swap (f q) (g u) else swap (g v) w
  have hd : ∀ k h, MulAut.conj (d k) (R (base φ h)) = R (base φ h) := by
    intro k h
    unfold d
    split
    · apply swap_comm <;> simp only [rf, rg, hq.anchor h, hu h]
    · apply swap_comm <;> simp only [rg, rw', hv h]
  obtain ⟨t, ht⟩ := twist R d hd
  let e := fun z => swap (f q) (g u) (g z)
  have eg : ∀ z, z ≠ u → e z = g z := by
    intro z hz
    exact swap_apply_of_ne_of_ne (by simp [g, f]) (fun h => hz (Sum.inl.inj (Sum.inr.inj h)))
  have ev := eg v ne.symm
  refine ⟨Z, t, f, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (swap (f q) (g u)).injective.comp (show Function.Injective g from
      fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
  · exact swap_apply_right _ _
  · intro z; rw [ev]; simp [f, g]
  · intro a
    have h := ht (!i) a w
    rw [rw'] at h
    rw [ev]
    simpa [d] using h
  · intro k a z h
    have he := ht k a (f z)
    rw [rf] at he
    rcases h with hn|⟨hz, hr⟩
    · simpa [d, hn, swap_apply_of_ne_of_ne, f, g, w] using he
    by_cases hi : k = i
    · have aux : ∀ z, z ≠ q → d k (f z) = f z := by
        intro z hn
        unfold d
        rw [if_pos hi]
        exact swap_apply_of_ne_of_ne (fun h => hn (Sum.inl.inj h)) (by simp [f, g])
      rwa [aux z hz, aux _ hr] at he
    · simpa [d, hi, swap_apply_of_ne_of_ne, f, g, w] using he
  · intro k a z h
    have he := ht k a (g z)
    rw [rg] at he
    by_cases hi : k = i
    · simpa only [d, if_pos hi, e] using he
    obtain ⟨hz, hz', hr, hr'⟩ := h.resolve_left hi
    rw [eg _ hz, eg _ hr]
    have aux : ∀ z, z ≠ v → d k (g z) = g z := by
      intro z hn
      unfold d
      rw [if_neg hi]
      exact swap_apply_of_ne_of_ne (fun h => hn (Sum.inl.inj (Sum.inr.inj h)))
        (fun h => by cases Sum.inr.inj h)
    rwa [aux z hz', aux _ hr'] at he

/-- The word still carries p to q if only transitions of factor i incident to q
are changed. This keeps the inductive gluing argument independent of the word length. -/
def Route (φ : ∀ i, H →* F i) (i j : Bool) (x : PushoutI φ) :=
  ∃ (X : Type u) (r : Rep φ X) (p q : X),
    (j ≠ i ∨ p ≠ q) ∧ Fixed r j p ∧ Fixed r i q ∧
      ∀ (Y : Type u) (s : Rep φ Y) (f : X → Y),
        (∀ k a z, (k ≠ i ∨ (z ≠ q ∧ r (inc φ k a) z ≠ q)) →
          s (inc φ k a) (f z) = f (r (inc φ k a) z)) →
        s x (f p) = f q

lemma beginRoute (φ : ∀ i, H →* F i) (i : Bool) : Route φ i (!i) 1 := by
  refine ⟨PUnit.{u+1}, 1, PUnit.unit, PUnit.unit, Or.inl (by simp), fun _ => rfl,
    fun _ => rfl, ?_⟩
  intro Y s f _
  rw [map_one]
  rfl

lemma extendRoute {a : F i} (h : Route φ i j x)
    (s : Rep φ Y) {u v : Y} (hu : Anchored s u) (hv : Anchored s v)
    (ne : u ≠ v) (ha : s (inc φ i a) u = v) :
    ∃ (Z : Type u) (t : Rep φ Z) (p : Z) (e : Y → Z),
      Function.Injective e ∧ p ≠ e v ∧ Fixed t j p ∧ Fixed t (!i) (e v) ∧
      (∀ k b z, Away s i u v k b z → t (inc φ k b) (e z) = e (s (inc φ k b) z)) ∧
      ∀ (W : Type u) (r : Rep φ W) (f : Z → W),
        (∀ k b z, (k ≠ (!i) ∨ (z ≠ e v ∧ t (inc φ k b) z ≠ e v)) →
          r (inc φ k b) (f z) = f (t (inc φ k b) z)) →
        r (inc φ i a * x) (f p) = f (e v) := by
  obtain ⟨X, r, p, q, hn, hp, hq, hr⟩ := h
  obtain ⟨Z, t, f, e, he, heu, hd, hv', hf, hs⟩ := attach r s hq hu hv ne
  refine ⟨Z, t, f p, e, he, hd p, ?_, hv', hs, ?_⟩
  · intro b
    rw [hf j b p (by rw [hp b]; exact hn.imp_right fun h => ⟨h, h⟩), hp b]
  intro W R g hg
  have hx : R x (g (f p)) = g (f q) := by
    apply hr W R (g ∘ f)
    intro k b z hz
    simp only [Function.comp_apply]
    rw [hg k b _ (Or.inr ⟨hd z, by rw [hf k b z hz]; exact hd _⟩), hf k b z hz]
  rw [map_mul, Perm.mul_apply, hx, ← heu, hg i a _ (Or.inl (by simp)),
    hs i a u (Or.inl rfl), ha]

def cosRep (L : Subgroup G) : G →* Perm (G ⧸ L) := MulAction.toPermHom G (G ⧸ L)

lemma cosAct (L : Subgroup G) (a b : G) :
    cosRep L a (↑b) = ↑(a * b) := rfl

lemma cosStep (inj : ∀ i, Function.Injective (φ i)) {L : Subgroup (F i)}
    (hL : (φ i).range ≤ L) {a : F i} (ha : a ∉ L) (hn : a ∈ normalizer L) :
    let M := L.map (inc φ i)
    let s := cosRep M
    let u := (↑(1 : PushoutI φ) : PushoutI φ ⧸ M)
    let v := (↑(inc φ i a) : PushoutI φ ⧸ M)
    Anchored s u ∧ Anchored s v ∧ u ≠ v ∧ s (inc φ i a) u = v := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [cosAct, mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
    exact ⟨_, hL ⟨h, rfl⟩, of_apply_eq_base φ i h⟩
  · intro h
    rw [cosAct, eq_comm, QuotientGroup.eq, ← of_apply_eq_base φ i, ← mul_assoc, ← map_inv,
        ← map_mul, ← map_mul]
    refine ⟨_, ?_, rfl⟩
    have hh := (mem_normalizer_iff.mp ((normalizer (L : Set (F i))).inv_mem hn)
      (φ i h)).mp (hL ⟨h, rfl⟩)
    rwa [inv_inv] at hh
  · rw [Ne, QuotientGroup.eq, inv_one, one_mul]
    rintro ⟨b, hb, he⟩
    exact ha ((of_injective inj i he) ▸ hb)
  · rw [cosAct, mul_one]

lemma routeStep [∀ i, Group.IsNilpotent (F i)] (inj : ∀ i, Function.Injective (φ i))
    {a : F i} (ha : a ∉ (φ i).range) (h : Route φ i j x) :
    Route φ (!i) j (inc φ i a * x) := by
  obtain ⟨L, hL, ha', hn⟩ := stepSubgroup _ ha
  obtain ⟨hu, hv, ne, hs⟩ := cosStep inj hL ha' hn
  obtain ⟨Z, t, p, e, _, hp, hj, hi, _, hr⟩ := extendRoute h _ hu hv ne hs
  exact ⟨Z, t, p, _, Or.inr hp, hj, hi, hr⟩

lemma Path.route [∀ i, Group.IsNilpotent (F i)] (p : Path φ i j x)
    (inj : ∀ i, Function.Injective (φ i)) : Route φ (!i) (!j) x := by
  induction p with
  | one ha => simpa using routeStep inj ha (beginRoute φ _)
  | @step i k j a x ha h _ ih =>
    rw [← flip h] at ih
    exact routeStep inj ha ih

/-- The last step uses the coset space of the base itself. Starting at
C = c⁻¹, a third coset, the moves by B from R n to B * R n avoid both
attachment points. All moves by A are preserved. Thus iterating A * B
cannot return to C, and conjugating transfers this to the endpoint. -/
lemma escape (inj : ∀ i, Function.Injective (φ i)) (pr : ∀ i, (φ i).range ≠ ⊤)
    (ht : (φ i).range.index ≠ 2) {a : F i} (ha : a ∉ (φ i).range)
    (t : Rep φ X) :
    let M := (φ i).range.map (inc φ i)
    let u := (↑(1 : PushoutI φ) : PushoutI φ ⧸ M)
    let v := (↑(inc φ i a) : PushoutI φ ⧸ M)
    ∀ e : (PushoutI φ ⧸ M) → X, Function.Injective e →
      (∀ k b z, Away (cosRep M) i u v k b z →
        t (inc φ k b) (e z) = e (cosRep M (inc φ k b) z)) →
      ∃ g : PushoutI φ, ∀ n : ℕ, 0 < n → t (g ^ n) (e v) ≠ e v := by
  intro M u v e he act
  obtain ⟨c, hc, hca⟩ := extra ht ha
  obtain ⟨b, hb⟩ := outside pr (!i)
  let A := inc φ i a
  let B := inc φ (!i) b
  let C := inc φ i c⁻¹
  let R := fun n : ℕ => (A * B) ^ n * C
  let f := fun z : PushoutI φ => (↑z : PushoutI φ ⧸ M)
  have le : M ≤ (base φ).range := by
    rintro _ ⟨d, hd, rfl⟩
    exact fromBase i hd
  have miss : ∀ {g z : PushoutI φ}, g⁻¹ * z ∉ (base φ).range → f z ≠ f g := by
    intro g z hn eq
    exact hn (le (QuotientGroup.eq.mp eq.symm))
  have ne : i ≠ (!i) := by simp
  have paths : ∀ n, Path φ i i (R n) := by
    intro n
    induction n with
    | zero =>
      unfold R C
      rw [pow_zero, one_mul]
      exact .one (mt inv_mem_iff.mp hc)
    | succ n ih =>
      unfold R
      rw [pow_succ', mul_assoc, mul_assoc]
      exact .step ha ne (.step hb ne.symm ih)
  have bs : ∀ n, Path φ (!i) i (B * R n) :=
    fun n => .step hb ne.symm (paths n)
  have atB : ∀ n, t B (e (f (R n))) = e (f (B * R n)) := by
    intro n
    apply act (!i) b (f (R n))
    right
    refine ⟨miss ?_, miss ?_, miss ?_, miss ?_⟩
    · rw [inv_one, one_mul]
      exact (paths n).nonbase inj
    · cases n with
      | zero =>
        unfold R C
        rw [pow_zero, one_mul, ← map_inv, ← map_mul]
        exact (Path.one (show a⁻¹ * c⁻¹ ∉ (φ i).range by
          rw [← mul_inv_rev, inv_mem_iff]; exact hca)).nonbase inj
      | succ n =>
        change A⁻¹ * R (n + 1) ∉ (base φ).range
        unfold R
        rw [pow_succ', mul_assoc, mul_assoc, inv_mul_cancel_left]
        exact (bs n).nonbase inj
    · rw [inv_one, one_mul]
      exact (bs n).nonbase inj
    · rw [← map_inv]
      exact (Path.step (mt inv_mem_iff.mp ha) ne (bs n)).nonbase inj
  have along : ∀ n : ℕ, t ((A * B) ^ n) (e (f C)) = e (f (R n)) := by
    intro n
    induction n with
    | zero => simp [R]
    | succ n ih =>
      rw [pow_succ', map_mul, Perm.mul_apply, ih, map_mul, Perm.mul_apply, atB]
      have step : R (n+1) = A * (B * R n) := by
        simp only [R, pow_succ', mul_assoc]
      rw [step]
      exact act i a _ (Or.inl rfl)
  let d := C * A⁻¹
  have go : t d (e v) = e (f C) := by
    have hd : d = inc φ i (c⁻¹ * a⁻¹) := by rw [map_mul, map_inv]; rfl
    have h := act i (c⁻¹ * a⁻¹) v (Or.inl rfl)
    rw [← hd] at h
    rw [h]
    change e (f (C * A⁻¹ * A)) = _
    rw [inv_mul_cancel_right]
  refine ⟨d⁻¹ * (A * B) * d, ?_⟩
  intro n hn h
  have hd : d * (d⁻¹ * (A * B) * d) ^ n = (A * B) ^ n * d := by
    have hd' : d⁻¹ * (A * B) * d = MulAut.conj d⁻¹ (A * B) := by
      rw [MulAut.conj_apply, inv_inv]
    rw [hd', ← map_pow, MulAut.conj_apply, inv_inv, ← mul_assoc, mul_inv_cancel_left]
  have heq := congrArg (fun y => t d y) h
  change t d (t _ (e v)) = t d (e v) at heq
  rw [← Perm.mul_apply, ← map_mul, hd, map_mul, Perm.mul_apply, go, along] at heq
  apply miss (g := C) (z := R n) _ (he heq)
  cases n with
  | zero => contradiction
  | succ n =>
    change (inc φ i c⁻¹)⁻¹ * ((A * B) ^ (n+1) * C) ∉ _
    rw [pow_succ', mul_assoc, mul_assoc, ← map_inv, inv_inv, ← mul_assoc]
    unfold A
    rw [← map_mul]
    exact (Path.step hca ne (bs n)).nonbase inj

/-! ## Excluding an infinite-index stabilizer with the two prescribed factors -/

/-- The two fixed points give a subgroup containing one factor and a conjugate
of the other. The conjugating element belongs to the upper near Frattini subgroup. -/
structure Witness (φ : ∀ i, H →* F i) where
  K : Subgroup (PushoutI φ)
  infinite : Infinite (PushoutI φ ⧸ K)
  x : PushoutI φ
  hx : x ∈ upperNear (PushoutI φ)
  i : Bool
  left : ∀ a, inc φ (!i) a ∈ K
  right : ∀ b, x * inc φ i b * x⁻¹ ∈ K

lemma witnessOfFailure [∀ i, Group.IsNilpotent (F i)]
    (inj : ∀ i, Function.Injective (φ i)) (pr : ∀ i, (φ i).range ≠ ⊤)
    (bad : ¬ upperNear (PushoutI φ) ≤ (base φ).range) : Nonempty (Witness φ) := by
  have : ¬ ∀ i, (φ i).range.index = 2 := fun h => bad (bothTwo inj pr h)
  obtain ⟨i, ht⟩ := not_forall.mp this
  obtain ⟨a, w, ha, hn, p, hx⟩ := specialPath inj pr ht bad
  have hr := p.route inj
  simp only [Bool.not_not] at hr
  obtain ⟨hu, hv, ne, hs⟩ := cosStep inj (le_refl (φ i).range) ha hn
  obtain ⟨Z, t, z, e, he, _, hz, hq, act, run⟩ := extendRoute hr _ hu hv ne hs
  let q := e ↑(inc φ i a)
  let x := inc φ i a * w
  have go : t x z = q := run Z t id (fun _ _ _ _ => rfl)
  let K := (MulAction.stabilizer (Perm Z) q).comap t
  refine ⟨⟨K, ?_, x, hx, i, hq, ?_⟩⟩
  · rw [← index_eq_zero_iff_infinite]
    by_contra h
    obtain ⟨g, hg⟩ := escape inj pr ht ha t e he act
    obtain ⟨n, hn, _, hm⟩ := K.exists_pow_mem_of_index_ne_zero h g
    exact hg n hn hm
  · intro b
    change t (x * inc φ i b * x⁻¹) q = q
    rw [← go, map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply,
      ← Perm.mul_apply (t x)⁻¹, inv_mul_cancel, Perm.one_apply, hz b]

lemma Witness.all (w : Witness φ) (L : Subgroup (PushoutI φ)) (hle : w.K ≤ L)
    (hx : w.x ∈ L) : L = ⊤ := by
  apply generate
  intro k a
  by_cases e : k = w.i
  · subst k
    have h := L.mul_mem (L.mul_mem (L.inv_mem hx) (hle (w.right a))) hx
    rwa [← mul_assoc w.x⁻¹, inv_mul_cancel_left, inv_mul_cancel_right] at h
  · have eq := flip e
    subst k
    exact hle (w.left a)

lemma finiteResult [∀ i, Group.IsNilpotent (F i)] [∀ i, Finite (F i)]
    (inj : ∀ i, Function.Injective (φ i)) (pr : ∀ i, (φ i).range ≠ ⊤) :
    upperNear (PushoutI φ) ≤ (base φ).range := by
  by_contra hn
  obtain ⟨w⟩ := witnessOfFailure inj pr hn
  have : Group.FG (PushoutI φ) := by
    let f : (Σ i, F i) → PushoutI φ := fun x => inc φ x.1 x.2
    refine Group.fg_iff.mpr ⟨Set.range f, generate _ ?_, Set.finite_range f⟩
    exact fun i a => Subgroup.subset_closure ⟨⟨i, a⟩, rfl⟩
  obtain ⟨L, hl, hm⟩ := fg_extend w.K w.infinite
  have e := w.all L hl (Subgroup.mem_sInf.mp w.hx L hm)
  have he := index_eq_zero_iff_infinite.mpr hm.1
  rw [e, index_top] at he
  contradiction

lemma baseImage (f : PushoutI φ →* D) (k : Bool) :
    (f.comp (base φ)).range ≤ (f.comp (inc φ k)).range := by
  rintro _ ⟨h, rfl⟩
  exact ⟨φ k h, congrArg f (of_apply_eq_base φ k h)⟩

lemma properImage (f : PushoutI φ →* D)
    (sep : ∀ k, f x ∉ (f.comp (inc φ k)).range) (k : Bool) :
    ¬ (f.comp (inc φ k)).range ≤ (f.comp (base φ)).range := by
  intro he
  apply sep (!k)
  let R := (f.comp (inc φ (!k))).range
  have hall : R.comap f = ⊤ := by
    apply generate
    intro l a
    by_cases e : l = k
    · subst l
      exact baseImage f (!k) (he ⟨a, rfl⟩)
    · have eq := flip e
      subst l
      exact ⟨a, rfl⟩
  exact (show x ∈ R.comap f by rw [hall]; exact mem_top _)

/-- A finite image that distinguishes x from both factors gives a quotient
onto a new amalgam, this time with finite nilpotent factors. -/
lemma finiteSeparation [∀ i, Group.IsNilpotent (F i)] [Finite D]
    (f : PushoutI φ →* D) (hx : x ∈ upperNear (PushoutI φ))
    (sep : ∀ k, f x ∉ (f.comp (inc φ k)).range) : False := by
  let R := fun k => (f.comp (inc φ k)).range
  let C := (f.comp (base φ)).range
  let ψ : ∀ k, C →* R k := fun k => Subgroup.inclusion (baseImage f k)
  let p := fun k => (f.comp (inc φ k)).rangeRestrict
  let b := (f.comp (base φ)).rangeRestrict
  have ps : ∀ k, Function.Surjective (p k) :=
    fun k => MonoidHom.rangeRestrict_surjective _
  have nil : ∀ k, Group.IsNilpotent (R k) :=
    fun k => Group.nilpotent_of_surjective _ (ps k)
  have inj : ∀ k, Function.Injective (ψ k) :=
    fun k _ _ h => Subtype.ext (congrArg (fun y : R k => (y : D)) h)
  have pr : ∀ k, (ψ k).range ≠ ⊤ := by
    intro k hk
    apply properImage f sep k
    intro z hz
    have hm : (⟨z, hz⟩ : R k) ∈ (ψ k).range := by rw [hk]; exact mem_top _
    obtain ⟨y, hy⟩ := hm
    have e : (y : D) = z := congrArg Subtype.val hy
    exact e ▸ y.property
  let r := fun k => (inc ψ k).comp (p k)
  let c := (base ψ).comp b
  have hr : ∀ k, (r k).comp (φ k) = c := by
    intro k
    ext h : 1
    have e : p k (φ k h) = ψ k (b h) :=
      Subtype.ext (congrArg f (of_apply_eq_base φ k h))
    change inc ψ k (p k (φ k h)) = base ψ (b h)
    rw [e]
    exact of_apply_eq_base ψ k _
  let π := PushoutI.lift r c hr
  have sur : Function.Surjective π := by
    have ht : π.range = ⊤ := by
      apply generate
      intro k z
      obtain ⟨a, rfl⟩ := ps k z
      exact ⟨inc φ k a, lift_of r c hr a⟩
    intro z
    exact (show z ∈ π.range by rw [ht]; exact mem_top z)
  have hb : ∀ k, (R k).subtype.comp (ψ k) = C.subtype := fun _ => rfl
  let out := PushoutI.lift (fun k => (R k).subtype) C.subtype hb
  have fact : ∀ g, out (π g) = f g := by
    intro g
    induction g using PushoutI.induction_on with
    | of k a =>
      change out (PushoutI.lift r c hr (PushoutI.of k a)) = _
      rw [lift_of]
      exact lift_of (fun k => (R k).subtype) C.subtype hb (p k a)
    | base h =>
      change out (PushoutI.lift r c hr (base φ h)) = _
      rw [lift_base]
      exact lift_base (fun k => (R k).subtype) C.subtype hb (b h)
    | mul _ _ ih ik => rw [map_mul, map_mul, ih, ik, map_mul]
  obtain ⟨h, he⟩ := finiteResult inj pr (upper_map π sur hx)
  apply sep false
  rw [← fact x, ← he]
  apply baseImage f false
  have eq : out (base ψ h) = (h : D) := lift_base _ _ hb h
  rw [eq]
  exact h.property

/-- Maximize among subgroups avoiding x. If the result has infinite index,
it is maximal at infinite index. Otherwise its coset action distinguishes
x from both factor images, contrary to the finite-factor result. -/
lemma noWitness [∀ i, Group.IsNilpotent (F i)] (w : Witness φ) : False := by
  have hnot : w.x ∉ w.K := by
    intro hx
    have he := index_eq_zero_iff_infinite.mpr w.infinite
    rw [w.all w.K le_rfl hx, index_top] at he
    contradiction
  obtain ⟨L, hl, hm⟩ := maximalAvoid w.K hnot
  rcases finite_or_infinite (PushoutI φ ⧸ L) with hf|hi
  · let f := cosRep L
    have hker : ∀ z, f z = 1 → z ∈ L := by
      intro z hz
      have eq := DFunLike.congr_fun hz (↑(1 : PushoutI φ) : PushoutI φ ⧸ L)
      change cosRep L z ↑(1 : PushoutI φ) = ↑(1 : PushoutI φ) at eq
      rwa [cosAct, mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul] at eq
    have avoid : ∀ z ∈ w.K, f z ≠ f w.x := by
      intro z hz eq
      have h := hker (w.x * z⁻¹) (by rw [map_mul, map_inv, eq, mul_inv_cancel])
      exact hm.1 (by simpa using L.mul_mem h (hl hz))
    apply finiteSeparation f w.hx
    intro k
    rintro ⟨a, ha⟩
    change f (inc φ k a) = f w.x at ha
    by_cases e : k = w.i
    · subst k
      apply avoid _ (w.right a)
      rw [map_mul, map_mul, map_inv, ha, mul_inv_cancel_right]
    · have eq := flip e
      subst k
      exact avoid _ (w.left a) ha
  · apply hm.1
    refine Subgroup.mem_sInf.mp w.hx L ⟨hi, ?_⟩
    intro M hM hle
    apply hm.2 _ hle
    intro hx
    have he := index_eq_zero_iff_infinite.mpr hM
    rw [w.all M (hl.trans hle) hx, index_top] at he
    contradiction

end Near

theorem OMA.solution : type_of% @OMA.S_kourovka_19_6a_upper_near_frattini.main := by
  intro F _ _ H _ φ inj pr
  by_contra bad
  obtain ⟨w⟩ := Near.witnessOfFailure inj pr bad
  exact Near.noWitness w
