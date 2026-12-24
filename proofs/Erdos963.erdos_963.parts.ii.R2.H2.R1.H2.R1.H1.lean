import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R1

/-!
The bounded-ratio step of Erdős 963. The pivot and scale argument is due to
Plasma AI's [Multiscale averaging with deficient pivots, L212](https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/theory/number_theory/L212_bounded_ratio_dissociated_subset/_proof.md).

The first bit at which two elements disagree identifies the level of their split.
At a pivot, keep the nearest representative of each of the cheapest `k` levels.
A total distance less than the pivot gives a dissociated set. If every pivot fails,
the normalized total cost is at least twice the number of elements. Counting
missing levels in dyadic subintervals gives a strict upper bound on that same cost.
-/

namespace BoundedRatioDissociation

open Finset
open scoped BigOperators

/-- The compatible bit strings for distinct pivots belong to disjoint subcubes. -/
private theorem binary_budget {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (levels bits : α → Finset ι)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ j ∈ levels x, j ∈ levels y ∧ (j ∈ bits x ↔ j ∉ bits y)) :
    ∑ x ∈ S, 2 ^ (Fintype.card ι - (levels x).card) ≤ 2 ^ Fintype.card ι := by
  classical
  let C (x : α) := ((univ \ levels x).powerset).image (fun t => t ∪ (bits x ∩ levels x))
  have pick (x : α) {t : Finset ι} (ht : t ∈ C x) {j : ι} (hj : j ∈ levels x) :
      j ∈ t ↔ j ∈ bits x := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    have hju : j ∉ u := fun h => (mem_sdiff.mp (mem_powerset.mp hu h)).2 hj
    simp [hju, hj]
  have disj : (S : Set α).PairwiseDisjoint C := by
    intro x hx y hy hxy
    obtain ⟨j, hxj, hyj, hd⟩ := sep x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro t xt yt
    have px := pick x xt hxj
    have py := pick y yt hyj
    tauto
  have size (x : α) : (C x).card = 2 ^ (Fintype.card ι - (levels x).card) := by
    change (image _ _).card = _
    rw [card_image_of_injOn, card_powerset, card_sdiff_of_subset (subset_univ _), card_univ]
    intro u hu v hv he
    have hu' := mem_powerset.mp hu
    have hv' := mem_powerset.mp hv
    ext j
    by_cases hj : j ∈ levels x
    · have hju : j ∉ u := fun h => (mem_sdiff.mp (hu' h)).2 hj
      have hjv : j ∉ v := fun h => (mem_sdiff.mp (hv' h)).2 hj
      simp [hju, hjv]
    · simpa [hj] using (Finset.ext_iff.mp he j)
  calc
    _ = ∑ x ∈ S, (C x).card := sum_congr rfl fun x _ => (size x).symm
    _ = (S.biUnion C).card := (card_biUnion disj).symm
    _ ≤ (univ : Finset ι).powerset.card := card_le_card (fun _ _ => mem_powerset.mpr (subset_univ _))
    _ = _ := by simp

private def splitAt (j a b : ℕ) : Prop :=
  (∀ i < j, a.testBit i = b.testBit i) ∧ a.testBit j ≠ b.testBit j

private theorem splitAt_symm {j a b : ℕ} (h : splitAt j a b) : splitAt j b a :=
  ⟨fun i hi => (h.1 i hi).symm, Ne.symm h.2⟩

private theorem splitAt_unique {i j a b : ℕ} (hi : splitAt i a b) (hj : splitAt j a b) :
    i = j := by
  apply le_antisymm
  · exact le_of_not_gt (fun h => hj.2 (hi.1 _ h))
  · exact le_of_not_gt (fun h => hi.2 (hj.1 _ h))

private theorem splitAt_mod {j a b : ℕ} (h : splitAt j a b) {i : ℕ} (hi : i ≤ j) :
    a % 2 ^ i = b % 2 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases ht : t < i
  · rw [h.1 t (lt_of_lt_of_le ht hi)]
  · simp [ht]

private theorem splitAt_mod_ne {j a b : ℕ} (h : splitAt j a b) :
    a % 2 ^ (j+1) ≠ b % 2 ^ (j+1) := by
  intro he
  apply h.2
  simpa using congrArg (fun n : ℕ => n.testBit j) he

private noncomputable def levels (w : ℕ) (S : Finset ℕ) (x : ℕ) : Finset (Fin w) := by
  classical
  exact univ.filter (fun j => ∃ y ∈ S, splitAt j x y)

private theorem levels_mono {w : ℕ} {S T : Finset ℕ} (h : S ⊆ T) (x : ℕ) :
    levels w S x ⊆ levels w T x := by
  classical
  intro j hj
  obtain ⟨y,hy,hd⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _, y, h hy, hd⟩

private theorem levels_budget (w : ℕ) (S : Finset ℕ) (hw : ∀ x ∈ S, x < 2^w) :
    ∑ x ∈ S, 2 ^ (w - (levels w S x).card) ≤ 2 ^ w := by
  classical
  let bits (x : ℕ) : Finset (Fin w) := univ.filter (fun j => x.testBit j = true)
  have sep (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) (hne : x ≠ y) :
      ∃ j ∈ levels w S x, j ∈ levels w S y ∧ (j ∈ bits x ↔ j ∉ bits y) := by
    have ex : ∃ i, x.testBit i ≠ y.testBit i := by
      by_contra! he
      exact hne (Nat.eq_of_testBit_eq he)
    let i := Nat.find ex
    have hd : splitAt i x y := ⟨fun _ ht => not_not.mp (Nat.find_min ex ht), Nat.find_spec ex⟩
    have hi : i < w := by
      by_contra! h
      have big : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) h
      exact hd.2 ((Nat.testBit_lt_two_pow ((hw x hx).trans_le big)).trans
        (Nat.testBit_lt_two_pow ((hw y hy).trans_le big)).symm)
    let j : Fin w := ⟨i,hi⟩
    refine ⟨j, mem_filter.mpr ⟨mem_univ _,y,hy,hd⟩,
      mem_filter.mpr ⟨mem_univ _,x,hx,splitAt_symm hd⟩, ?_⟩
    simp only [bits, mem_filter, mem_univ, true_and]
    change x.testBit i = true ↔ ¬ y.testBit i = true
    have h := hd.2
    cases h1 : x.testBit i <;> cases h2 : y.testBit i <;> simp_all
  simpa using binary_budget S (levels w S) bits sep

private theorem equal_card_of_budget {a : ℕ} {B U V : Finset ℕ}
    (hu : U ⊆ B) (hv : V ⊆ B) (he : (∑ b ∈ U, b) = ∑ b ∈ V, b)
    (budget : (∑ b ∈ B, |(b : ℤ) - a|) < a) : U.card = V.card := by
  classical
  let f (T : Finset ℕ) (b : ℕ) : ℤ := if b ∈ T then (b : ℤ) - a else 0
  have restrict (T : Finset ℕ) (ht : T ⊆ B) :
      ∑ b ∈ B, f T b = (∑ b ∈ T, (b : ℤ)) - T.card * (a : ℤ) := by
    have e : B.filter (fun b => b ∈ T) = T := by ext b; simp; exact fun h => ht h
    simp only [f, ← sum_filter, e, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have bound : |(∑ b ∈ B, f U b) - ∑ b ∈ B, f V b| < a := by
    rw [← sum_sub_distrib]
    refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) budget
    intro b _
    by_cases h₁ : b ∈ U <;> by_cases h₂ : b ∈ V <;> simp [f,h₁,h₂]
    rw [abs_sub_comm]
  rw [restrict U hu, restrict V hv] at bound
  have e : (∑ b ∈ U, (b : ℤ)) = ∑ b ∈ V, (b : ℤ) := by simpa using congrArg (Nat.cast : ℕ → ℤ) he
  rw [e, show (∑ b ∈ V, (b : ℤ)) - U.card * (a : ℤ) - ((∑ b ∈ V, (b : ℤ)) - V.card * (a : ℤ)) =
    ((V.card : ℤ) - U.card) * a by ring, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at bound
  by_contra bad
  have hin : (V.card : ℤ) ≠ (U.card : ℤ) := by exact_mod_cast Ne.symm bad
  have hone : 1 ≤ |(V.card : ℤ) - U.card| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hin)
    omega
  nlinarith [mul_le_mul_of_nonneg_right hone (Int.natCast_nonneg a)]

private theorem one_residue {m a y : ℕ} (U : Finset ℕ)
    (h : ∀ u ∈ U, u ≠ y → u ≡ a [MOD m]) :
    (∑ u ∈ U, u) + a ≡ U.card * a + (if y ∈ U then y else a) [MOD m] := by
  classical
  by_cases hy : y ∈ U
  · have hs := Nat.ModEq.sum (s := U.erase y) (g := fun _ => a)
      (fun u hu => h u (mem_of_mem_erase hu) (ne_of_mem_erase hu))
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hs
    rw [if_pos hy, ← sum_erase_add _ _ hy]
    have hc := card_erase_add_one hy
    rw [← hc, Nat.succ_mul]
    convert (hs.add_right (y+a)) using 1 <;> omega
  · have hs := Nat.ModEq.sum (s := U) (g := fun _ => a)
      (fun u hu => h u hu (fun eq => hy (eq ▸ hu)))
    simpa only [if_neg hy, sum_const, nsmul_eq_mul, Nat.cast_id] using hs.add_right a

/-- Remove representatives in order of their first differing bit. Equal size and equal
sum determine the membership of the next representative modulo the next power of two. -/
private theorem pivot_equal {w a : ℕ} (b : Fin w → ℕ) (J : Finset (Fin w)) :
    (∀ i ∈ J, splitAt i a (b i)) →
    ∀ U V : Finset ℕ, U ⊆ insert a (J.image b) → V ⊆ insert a (J.image b) →
      U.card = V.card → (∑ u ∈ U, u) = (∑ v ∈ V, v) → U = V := by
  classical
  induction J using Finset.induction_on_min with
  | empty =>
    intro _ U V hu hv hc _
    simp only [image_empty, insert_empty_eq, subset_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  | insert j J hj ih =>
    intro hb U V hu hv hc he
    let m := 2 ^ (j.val + 1)
    have hbad : ¬ a ≡ b j [MOD m] := splitAt_mod_ne (hb j (mem_insert_self _ _))
    have hrest : ∀ i ∈ J, splitAt i a (b i) := fun i hi => hb i (mem_insert_of_mem hi)
    have hmod (t : ℕ) (ht : t ∈ insert a ((insert j J).image b)) (htj : t ≠ b j) :
        t ≡ a [MOD m] := by
      rcases mem_insert.mp ht with h | h
      · subst t; rfl
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        rcases mem_insert.mp hi with eq | hi
        · exact (htj (congrArg b eq)).elim
        · exact (splitAt_mod (hrest i hi) (show j.val+1 ≤ i.val from hj i hi)).symm
    have h1 := one_residue (m := m) (a := a) (y := b j) U (fun t ht => hmod t (hu ht))
    have h2 := one_residue (m := m) (a := a) (y := b j) V (fun t ht => hmod t (hv ht))
    rw [hc,he] at h1
    have eq := Nat.ModEq.add_left_cancel' (V.card*a) (h1.symm.trans h2)
    have hmm : b j ∈ U ↔ b j ∈ V := by
      by_cases x : b j ∈ U <;> by_cases y : b j ∈ V <;> simp_all [Nat.ModEq.comm]
    have rest (T : Finset ℕ) (ht : T ⊆ insert a ((insert j J).image b)) :
        T.erase (b j) ⊆ insert a (J.image b) := by
      intro t ht'
      have h := ht (mem_of_mem_erase ht')
      simp only [image_insert, mem_insert] at h ⊢
      exact h.elim Or.inl (fun z => Or.inr (z.resolve_left (ne_of_mem_erase ht')))
    by_cases x : b j ∈ U
    · have y := hmm.mp x
      have cc : (U.erase (b j)).card = (V.erase (b j)).card := by simp [card_erase_of_mem, x,y,hc]
      have ss : (∑ u ∈ U.erase (b j), u) = ∑ v ∈ V.erase (b j), v := by
        have s₁ := sum_erase_add (s := U) (fun t => t) x
        have s₂ := sum_erase_add (s := V) (fun t => t) y
        omega
      have eq' := ih hrest _ _ (rest U hu) (rest V hv) cc ss
      simpa [insert_erase x, insert_erase y] using congrArg (insert (b j)) eq'
    · have y := mt hmm.mpr x
      exact ih hrest U V (by simpa [erase_eq_of_notMem x] using rest U hu)
        (by simpa [erase_eq_of_notMem y] using rest V hv) hc he


private def HasWitness (P : Finset ℕ) (k : ℕ) : Prop :=
  ∃ B ⊆ P, k + 1 ≤ B.card ∧ ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B →
    (∑ i ∈ U, i) = (∑ i ∈ V, i) → U = V

private theorem pivot_extract {w a k : ℕ} {P : Finset ℕ} (ha : a ∈ P)
    (b : Fin w → ℕ) (J : Finset (Fin w)) (hc : k ≤ J.card)
    (hb : ∀ i ∈ J, b i ∈ P) (hd : ∀ i ∈ J, splitAt i a (b i))
    (hs : (∑ i ∈ J, |(b i : ℤ) - a|) < a) : HasWitness P k := by
  classical
  have inj : Set.InjOn b ↑J := by
    intro i hi j hj eq
    exact Fin.ext (splitAt_unique (hd i hi) (eq ▸ hd j hj))
  have ha' : a ∉ J.image b := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have bad := (hd i hi).2
    simp [e] at bad
  have budget : (∑ x ∈ insert a (J.image b), |(x : ℤ) - a|) < a := by
    simpa [sum_insert ha', sum_image inj] using hs
  refine ⟨insert a (J.image b), insert_subset ha (image_subset_iff.mpr hb), ?_, ?_⟩
  · simpa [card_insert_of_notMem ha', card_image_of_injOn inj] using Nat.add_le_add_right hc 1
  · intro U V hu hv he
    exact pivot_equal b J hd U V hu hv (equal_card_of_budget hu hv he budget) he

private theorem cheapest {α : Type*} [DecidableEq α] (c : α → ℕ) (S : Finset α)
    (q : ℕ) (hq : q ≤ S.card) : ∃ J ⊆ S, J.card = q ∧
      ∀ u ∈ J, ∀ v ∈ S, v ∉ J → c u ≤ c v := by
  classical
  induction q with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ q ih =>
    obtain ⟨J,hJ,hc,horder⟩ := ih (by omega)
    have diff : (S \ J).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset hJ,hc]
      omega
    obtain ⟨y,hy,hymin⟩ := exists_min_image (S \ J) c diff
    obtain ⟨hyS,hyJ⟩ := mem_sdiff.mp hy
    refine ⟨insert y J,insert_subset hyS hJ,by simp [card_insert_of_notMem hyJ,hc],?_⟩
    intro u hu v hv hvJ
    have hv' : v ∉ J := fun h => hvJ (mem_insert_of_mem h)
    rcases mem_insert.mp hu with rfl | hu
    · exact hymin v (mem_sdiff.mpr ⟨hv,hv'⟩)
    · exact horder u hu v hv hv'


private theorem levels_mass (w : ℕ) (S : Finset ℕ) (hw : ∀ x ∈ S, x < 2^w) :
    (∑ x ∈ S, (1:ℚ) / 2^(levels w S x).card) ≤ 1 := by
  have h := levels_budget w S hw
  have hwpos : 0 < (2:ℚ)^w := by positivity
  apply (mul_le_mul_iff_of_pos_right hwpos).mp
  rw [sum_mul, one_mul]
  apply le_trans (b := ∑ x ∈ S, (2:ℚ)^(w-(levels w S x).card)) _ (by exact_mod_cast h)
  apply le_of_eq
  apply sum_congr rfl
  intro x hx
  have hm : (levels w S x).card ≤ w := by simpa using card_le_univ (levels w S x)
  rw [show (2:ℚ)^w = 2^(w-(levels w S x).card) * 2^(levels w S x).card by
    rw [← pow_add, Nat.sub_add_cancel hm]]
  field_simp

private theorem deficit_estimate (k m t : ℕ) :
    ((k-m:ℕ):ℚ) ≤ t + (2:ℚ)^k / (2^(t+1) * 2^m) := by
  by_cases h : k ≤ m+t
  · have le : ((k-m:ℕ):ℚ) ≤ t := by exact_mod_cast (by omega : k-m ≤ t)
    exact le.trans (le_add_of_nonneg_right (by positivity))
  · let d := k-(m+(t+1))
    have hk : k = d+((t+1)+m) := by dsimp [d]; omega
    have hm : k-m = t+(d+1) := by omega
    rw [hm, Nat.cast_add, add_le_add_iff_left, hk, pow_add, pow_add (2:ℚ) (t+1) m]
    have hd : ((d+1:ℕ):ℚ) ≤ (2:ℚ)^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
    convert hd using 1
    field_simp

private def bucket (A L s x : ℕ) : Fin (2^s) :=
  ⟨min (2^s-1) (((x-A)*2^s)/L), by have : 0 < 2^s := pow_pos (by decide) _; omega⟩

private theorem bucket_bounds {A L s x : ℕ} (hL : 0<L) (hx : x ≤ A+L) :
    (bucket A L s x).val * L ≤ (x-A)*2^s ∧
    (x-A)*2^s ≤ ((bucket A L s x).val+1)*L := by
  let n := (x-A)*2^s
  have hn : n ≤ 2^s*L := by
    dsimp [n]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  change min _ (n/L) * L ≤ n ∧ n ≤ (min _ (n/L)+1)*L
  constructor
  · exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  · by_cases h : n/L ≤ 2^s-1
    · simpa [min_eq_right h,Nat.mul_comm] using (Nat.lt_mul_div_succ n hL).le
    · have : 2^s-1+1 = 2^s := by have := Nat.two_pow_pos s; omega
      simpa [min_eq_left (by omega : 2^s-1 ≤ n/L),this] using hn

private def distN (a y : ℕ) := ((y:ℤ)-a).natAbs

private theorem bucket_diameter {A L s a y : ℕ} (hL : 0<L) (ha : A≤a) (ha' : a≤A+L)
    (hy : A≤y) (hy' : y≤A+L) (he : bucket A L s a = bucket A L s y) :
    2^s * distN a y ≤ L := by
  obtain ⟨a₁,a₂⟩ := bucket_bounds (s:=s) hL ha'
  obtain ⟨y₁,y₂⟩ := bucket_bounds (s:=s) hL hy'
  rw [he] at a₁ a₂
  have h₁ : (a-A)*2^s ≤ (y-A)*2^s + L := by nlinarith
  have h₂ : (y-A)*2^s ≤ (a-A)*2^s + L := by nlinarith
  unfold distN
  zify [ha,hy] at h₁ h₂ ⊢
  rcases le_total (a:ℤ) y with h | h
  · rw [abs_of_nonneg (by omega)]; linarith only [h₂]
  · rw [abs_of_nonpos (by omega)]; linarith only [h₁]


/-- Apply the bit-string bound within each of the cells of a partition. -/
private theorem partition_deficit (w k t : ℕ) (P : Finset ℕ) (g : ℕ → Fin (2^(t+1)))
    (hw : ∀ x ∈ P, x < 2^w) (hk : 2^k ≤ P.card) :
    (∑ x ∈ P, ((k-(levels w (P.filter (fun y => g y = g x)) x).card:ℕ):ℚ)) ≤
      (t+1)*P.card := by
  classical
  let f (x : ℕ) : ℚ := (k-(levels w (P.filter (fun y => g y = g x)) x).card : ℕ)
  let W : ℚ := (2:ℚ)^k / 2^(t+1)
  have cell (j : Fin (2^(t+1))) :
      ∑ x ∈ P.filter (fun y => g y = j), f x ≤
      ∑ _x ∈ P.filter (fun y => g y = j), (t:ℚ) + W := by
    let T := P.filter (fun y => g y = j)
    have mass := levels_mass w T (fun x hx => hw x (mem_filter.mp hx).1)
    change ∑ x ∈ T, f x ≤ (∑ _x ∈ T, (t:ℚ)) + W
    calc
      _ ≤ ∑ x ∈ T, ((t:ℚ) + W * (1 / 2^(levels w T x).card)) := by
        apply sum_le_sum
        intro x hx
        dsimp only [f]
        rw [(mem_filter.mp hx).2]
        apply (deficit_estimate k (levels w T x).card t).trans_eq
        dsimp only [W]
        field_simp
      _ = (∑ _x ∈ T, (t:ℚ)) + W * ∑ x ∈ T, (1:ℚ)/2^(levels w T x).card := by
        rw [sum_add_distrib,mul_sum]
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left mass (show 0 ≤ W by dsimp [W]; positivity); linarith
  have total := sum_le_sum (s:=univ) (fun j _ => cell j)
  rw [sum_fiberwise, sum_add_distrib, sum_fiberwise] at total
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at total
  have eq : (2:ℚ)^(t+1)*W = 2^k := by dsimp [W]; field_simp
  rw [eq] at total
  have hk' : (2:ℚ)^k ≤ P.card := by exact_mod_cast hk
  change ∑ x ∈ P, f x ≤ _
  linarith only [total,hk']

/-- Excess above the threshold at scale `t`, summed over the selected distances. -/
private def potential {ι : Type*} (t : ℕ) (D : Finset ι) (z : ι → ℚ) :=
  ∑ i ∈ D, max ((2:ℚ)^t*z i-1) 0

private theorem potential_step {ι : Type*} (t : ℕ) (D : Finset ι) (z : ι → ℚ) :
    potential (t+1) D z ≤ 2*potential t D z +
      (D.filter (fun i => 1 < 2^(t+1)*z i)).card := by
  classical
  rw [show ((D.filter (fun i => 1 < 2^(t+1)*z i)).card:ℚ) =
    ∑ i ∈ D, (if 1 < 2^(t+1)*z i then 1 else 0:ℚ) by simp]
  unfold potential
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [pow_succ]
  split_ifs with h
  · apply max_le <;> linarith [le_max_left ((2:ℚ)^t*z i-1) 0,le_max_right ((2:ℚ)^t*z i-1) 0]
  · apply max_le <;> linarith [le_max_right ((2:ℚ)^t*z i-1) 0]

private theorem potential_cost {ι : Type*} (t : ℕ) (D : Finset ι) (z : ι → ℚ) :
    (2:ℚ)^t*(∑ i ∈ D, z i) ≤ D.card + potential t D z := by
  unfold potential
  rw [mul_sum,show (D.card:ℚ) = ∑ _i ∈ D, (1:ℚ) by simp,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith [le_max_left ((2:ℚ)^t*z i-1) 0]


private noncomputable def SmallAt (A L w : ℕ) (P : Finset ℕ) (s x : ℕ) :=
  levels w (P.filter (fun y => bucket A L s y = bucket A L s x)) x

/-- Missing levels receive cost one. The unused bit-string mass pays for their deficit. -/
private theorem pivot_data {A L w k a : ℕ} {P : Finset ℕ}
    (hL : 0 < L) (hA : 3*L ≤ A) (ha : a ∈ P)
    (bounds : ∀ x ∈ P, A ≤ x ∧ x ≤ A+L) (bad : ¬ HasWitness P k) :
    ∃ (D : Finset (Fin w ⊕ ℕ)) (z : Fin w ⊕ ℕ → ℚ),
      D.card = k ∧ (∀ i ∈ D, z i ≤ 1) ∧
      3 ≤ (∑ i ∈ D, z i) + (2:ℚ)^k / 2^(levels w P a).card ∧
      ∀ s, (D.filter (fun i => 1 < 2^s*z i)).card ≤ k-(SmallAt A L w P s a).card := by
  classical
  let S := levels w P a
  have pick (j : Fin w) (hj : j ∈ S) : ∃ y ∈ P, splitAt j a y ∧
      ∀ v ∈ P, splitAt j a v → distN a y ≤ distN a v := by
    let Y := P.filter (fun y => splitAt j a y)
    obtain ⟨v,hv,hs⟩ := (mem_filter.mp hj).2
    obtain ⟨y,hy,hmin⟩ := exists_min_image Y (distN a) ⟨v,mem_filter.mpr ⟨hv,hs⟩⟩
    exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,
      fun u hu h => hmin u (mem_filter.mpr ⟨hu,h⟩)⟩
  let b (j : Fin w) := if hj : j ∈ S then (pick j hj).choose else a
  have spec (j : Fin w) (hj : j ∈ S) : b j ∈ P ∧ splitAt j a (b j) ∧
      ∀ v ∈ P, splitAt j a v → distN a (b j) ≤ distN a v := by
    simpa [b,hj] using (pick j hj).choose_spec
  let c (j : Fin w) := distN a (b j)
  obtain ⟨J,hJ,hc,horder⟩ := cheapest c S (min k S.card) (min_le_right _ _)
  let D := J.disjSum (range (k-J.card))
  let z : Fin w ⊕ ℕ → ℚ := Sum.elim (fun j => (c j:ℚ)/L) (fun _ => 1)
  have hdc : D.card = k := by simp only [D,card_disjSum,card_range]; omega
  have lp : (0:ℚ)<L := by exact_mod_cast hL
  have cost : (∑ i ∈ D, z i) = (∑ j ∈ J, (c j:ℚ))/L + ((k-J.card:ℕ):ℚ) := by
    simp [D,z,sum_div]
  refine ⟨D,z,hdc,?_,?_,?_⟩
  · intro i hi
    cases i with
    | inr u => exact le_rfl
    | inl j =>
      have hy := (spec j (hJ (inl_mem_disjSum.mp hi))).1
      change (distN a (b j):ℚ)/L ≤ 1
      apply (div_le_one lp).mpr
      have h₁ := bounds a ha
      have h₂ := bounds (b j) hy
      have : distN a (b j) ≤ L := by unfold distN; omega
      exact_mod_cast this
  · rw [cost]
    change 3 ≤ _ + (2:ℚ)^k / 2^S.card
    by_cases h : k ≤ S.card
    · have hcard : k ≤ J.card := by omega
      have hs : a ≤ ∑ j ∈ J, c j := by
        by_contra! hh
        apply bad (pivot_extract ha b J hcard (fun j hj => (spec j (hJ hj)).1)
          (fun j hj => (spec j (hJ hj)).2.1) ?_)
        have hcast : (∑ j ∈ J, (c j:ℤ)) < a := by exact_mod_cast hh
        simpa [c,distN] using hcast
      have enoughCost : (3:ℚ) ≤ (∑ j ∈ J, (c j:ℚ))/L := by
        apply (le_div_iff₀ lp).mpr
        exact_mod_cast (hA.trans ((bounds a ha).1.trans hs))
      have : 0 ≤ (2:ℚ)^k / 2^S.card := by positivity
      linarith [Nat.cast_nonneg (α:=ℚ) (k-J.card)]
    · let d := k-S.card
      have h₁ : 1 ≤ d := by dsimp [d]; omega
      have h₂ : 2 ≤ (2:ℚ)^d := by
        exact_mod_cast (show 2 ≤ 2^d from (Nat.pow_le_pow_right (by decide : 0<2) h₁))
      have eq : (2:ℚ)^k / 2^S.card = 2^d := by
        conv_lhs => lhs; rw [show k=d+S.card by dsimp [d]; omega,pow_add]
        field_simp
      have h₃ : (1:ℚ) ≤ ((k-J.card:ℕ):ℚ) := by exact_mod_cast (by omega : 1 ≤ k-J.card)
      have h₄ : 0 ≤ (∑ j ∈ J, (c j:ℚ))/L := by positivity
      rw [eq]; linarith
  · intro s
    let T := SmallAt A L w P s a
    have hT : T ⊆ S := levels_mono (filter_subset _ _) _
    have localCost (j : Fin w) (hj : j ∈ T) : 2^s*c j ≤ L := by
      obtain ⟨v,hv,hd⟩ := (mem_filter.mp hj).2
      obtain ⟨hvP,hbin⟩ := mem_filter.mp hv
      exact (Nat.mul_le_mul_left _ ((spec j (hT hj)).2.2 v hvP hd)).trans
        (bucket_diameter hL (bounds a ha).1 (bounds a ha).2 (bounds v hvP).1
          (bounds v hvP).2 hbin.symm)
    let low := D.filter (fun i => ¬ 1 < 2^s*z i)
    have lowCard (K : Finset (Fin w)) (sub : K ⊆ J) (sm : ∀ j ∈ K, 2^s*c j ≤ L) :
        K.card ≤ low.card := by
      apply card_le_card_of_injOn (fun j => Sum.inl j)
      · intro j hj
        apply mem_filter.mpr
        refine ⟨inl_mem_disjSum.mpr (sub hj),not_lt.mpr ?_⟩
        change (2:ℚ)^s*((c j:ℚ)/L) ≤ 1
        rw [← mul_div_assoc,div_le_one lp]
        exact_mod_cast sm j hj
      · exact Sum.inl_injective.injOn
    have many : min k T.card ≤ low.card := by
      by_cases sub : T ⊆ J
      · exact (min_le_right _ _).trans (lowCard T sub localCost)
      · obtain ⟨v,hv,hvJ⟩ := not_subset.mp sub
        have hsmall (j : Fin w) (hj : j ∈ J) : 2^s*c j ≤ L :=
          (Nat.mul_le_mul_left _ (horder j hj v (hT hv) hvJ)).trans (localCost v hv)
        have hts := card_le_card hT
        exact (show min k T.card ≤ J.card by omega).trans (lowCard J Subset.rfl hsmall)
    have partition := D.card_filter_add_card_filter_not (fun i => 1 < 2^s*z i)
    change _ + low.card = D.card at partition
    rw [hdc] at partition
    change _ ≤ k-T.card
    omega


private theorem bounded_witness {A L w k : ℕ} {P : Finset ℕ}
    (hL : 0<L) (hA : 3*L ≤ A) (hk : 2^k ≤ P.card)
    (bounds : ∀ x ∈ P, A ≤ x ∧ x ≤ A+L) (hw : ∀ x ∈ P, x < 2^w) : HasWitness P k := by
  classical
  by_contra bad
  choose! D z hc hz hlo hsm using fun a (ha : a ∈ P) =>
    pivot_data (w:=w) hL hA ha bounds bad
  let n : ℚ := P.card
  let F (t : ℕ) := ∑ a ∈ P, potential t (D a) (z a)
  let C := ∑ a ∈ P, ∑ i ∈ D a, z a i
  have hk' : (2:ℚ)^k ≤ n := by dsimp [n]; exact_mod_cast hk
  have npos : 0 < n := lt_of_lt_of_le (by positivity) hk'
  have mass := levels_mass w P hw
  have lower : 2*n ≤ C := by
    have hl := sum_le_sum (s:=P) (fun a ha => hlo a ha)
    rw [sum_add_distrib] at hl
    have hr : (∑ x ∈ P, (2:ℚ)^k / 2^(levels w P x).card) ≤ n := by
      calc
        _ = (2:ℚ)^k*(∑ x ∈ P, 1/2^(levels w P x).card) := by
          simp [mul_sum,div_eq_mul_inv]
        _ ≤ (2:ℚ)^k := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left mass (show 0 ≤ (2:ℚ)^k by positivity)
        _ ≤ n := hk'
    simp only [sum_const, nsmul_eq_mul] at hl
    change n*3 ≤ C + _ at hl
    linarith only [hl,hr]
  have base : F 0 = 0 := by
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro i hi
    simp only [pow_zero,one_mul,max_eq_right_iff]
    linarith [hz a ha i hi]
  have step (t : ℕ) : F (t+1) ≤ 2*F t + (t+1)*n := by
    have bound := partition_deficit w k t P (bucket A L (t+1)) hw hk
    have normed : (∑ a ∈ P, ((D a).filter (fun i => 1 < 2^(t+1)*z a i)).card : ℚ) ≤ (t+1)*n := by
      apply le_trans _ bound
      apply sum_le_sum
      intro a ha
      exact_mod_cast hsm a ha (t+1)
    have hs := sum_le_sum (s:=P) (fun a _ => potential_step t (D a) (z a))
    rw [sum_add_distrib,← mul_sum] at hs
    exact hs.trans (add_le_add le_rfl normed)
  have upper (t : ℕ) : F t ≤ ((2:ℚ)^(t+1)-t-2)*n := by
    induction t with
    | zero => simp [base]
    | succ t ih =>
      have h := step t
      push_cast
      rw [pow_succ (2:ℚ) (t+1)]
      linarith only [h,ih]
  have hcst := sum_le_sum (s:=P) (fun a ha => potential_cost k (D a) (z a))
  rw [← mul_sum,sum_add_distrib] at hcst
  have cnt : (∑ a ∈ P, ((D a).card:ℚ)) = n*k := by
    have h : ∀ a ∈ P, ((D a).card:ℚ) = k := fun a ha => by exact_mod_cast hc a ha
    simp [sum_congr rfl h,n]
  rw [cnt] at hcst
  change 2^k*C ≤ n*k+F k at hcst
  have top := upper k
  rw [pow_succ] at top
  have bot := mul_le_mul_of_nonneg_left lower (show 0 ≤ (2:ℚ)^k by positivity)
  linarith only [hcst,top,bot,npos]

theorem bounded_ratio (k : ℕ) (P : Finset ℕ) (hpos : 0 ∉ P) (hk : 2 ^ k ≤ P.card)
    (hr : ∀ a ∈ P, ∀ b ∈ P, 3*b ≤ 4*a) :
    ∃ B ⊆ P, k+1 ≤ B.card ∧ ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B →
      (∑ i ∈ U, i) = (∑ i ∈ V, i) → U=V := by
  classical
  have ne : P.Nonempty := card_pos.mp ((Nat.two_pow_pos k).trans_le hk)
  let A := P.min' ne
  let M := P.max' ne
  have ha : A ∈ P := min'_mem P ne
  have hm : M ∈ P := max'_mem P ne
  have bound (x : ℕ) (hx : x ∈ P) : A≤x ∧ x≤M := ⟨min'_le _ _ hx,le_max' _ _ hx⟩
  by_cases he : A=M
  · have eq : P = {A} := by
      ext x
      constructor
      · intro hx; have := bound x hx; simp only [mem_singleton]; omega
      · intro hx; exact (mem_singleton.mp hx) ▸ ha
    rw [eq,card_singleton] at hk
    have h0 := Nat.lt_two_pow_self (n:=k)
    have : k=0 := by omega
    subst k
    refine ⟨{A},singleton_subset_iff.mpr ha,by simp,?_⟩
    intro U V hu hv h
    have hA : 0 < A := Nat.pos_of_ne_zero (fun e => hpos (e ▸ ha))
    rcases subset_singleton_iff.mp hu with rfl | rfl <;>
      rcases subset_singleton_iff.mp hv with rfl | rfl <;> simp_all
  · let L := M-A
    have hAM := (bound M hm).1
    have hL : 0<L := by dsimp [L]; omega
    have e : A+L=M := by dsimp [L]; omega
    have ratio := hr A ha M hm
    apply bounded_witness (A:=A) (L:=L) (w:=M+1) hL (by omega) hk
    · intro x hx; rw [e]; exact bound x hx
    · intro x hx; exact (bound x hx).2.trans_lt ((Nat.lt_succ_self M).trans (Nat.lt_two_pow_self (n:=M+1)))

end BoundedRatioDissociation

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R1.H1 := BoundedRatioDissociation.bounded_ratio
