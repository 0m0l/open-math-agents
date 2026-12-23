import OMAReductions.R_oeis_a372032_R2
import Mathlib

/-! The prefix and partner lemmas below are by @er3s56, building on @RoaringRagnar's dyadic argument. They are reproduced from the signed project source at https://github.com/er3s56/open-math-agents/blob/f518243aae54deb0ecbba2bebdae0b87d799c4fa/research/oeis-a372032/A372032XorPartners.lean. The arithmetic progression theorems below are proved separately. -/

/-!
# Delayed XOR partners in the greedy sequence A372032

The pivot at step `k` is the OEIS term with index `k+1`. If a positive
number `m` never occurs, each pivot whose XOR partner with `m` is still
unused forces a new greedy choice strictly between 1 and `m`.
The definitions `terms`, `choose`, and `a` below come from the project's
original statement for https://oeis.org/A372032.
-/

namespace A372032

open OMA.S_oeis_a372032

noncomputable abbrev pivot (k : ℕ) : ℕ := (terms k).getD k 0
noncomputable abbrev pick (k : ℕ) : ℕ := choose (terms k) (k + 1)

def values : Set ℕ := Set.range (fun k : ℕ ↦ a (k + 1))

private def allowed (L : List ℕ) (t m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ 0 < m ^^^ t ∧ (m ^^^ t) ∉ L ∧ m ^^^ t ≠ m

private theorem twice (x t : ℕ) : (x ^^^ t) ^^^ t = x := by simp

private theorem changes (m t : ℕ) (ht : 0 < t) : m ^^^ t ≠ m := by
  intro he
  have : t = 0 := calc
    t = m ^^^ (m ^^^ t) := by simp
    _ = m ^^^ m := by rw [he]
    _ = 0 := Nat.xor_self _
  omega

private theorem exists_allowed (L : List ℕ) (t : ℕ) (ht : 0 < t) :
    ∃ m, allowed L t m := by
  let used := insert 0 L.toFinset
  let forbidden := used ∪ used.image (fun x ↦ x ^^^ t)
  obtain ⟨m, hm⟩ := forbidden.finite_toSet.exists_notMem
  have h1 : m ∉ used := fun h ↦ hm (Finset.mem_union_left _ h)
  have h2 : m ^^^ t ∉ used := fun h ↦
    hm (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m ^^^ t, h, twice m t⟩))
  simp only [used, Finset.mem_insert, List.mem_toFinset, not_or] at h1 h2
  exact ⟨m, Nat.pos_of_ne_zero h1.1, h1.2, Nat.pos_of_ne_zero h2.1, h2.2, changes m t ht⟩

private theorem succ_terms (k : ℕ) :
    terms (k + 1) = terms k ++ [pick k, pick k ^^^ pivot k] := rfl

private theorem length_terms (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [succ_terms]; simp [ih]; omega

private theorem mem_later {k j x : ℕ} (h : k ≤ j) (hx : x ∈ terms k) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_append_left _ ih

private theorem pivot_mem (k : ℕ) : pivot k ∈ terms k := by
  have h : k < (terms k).length := by rw [length_terms]; omega
  rw [pivot, List.getD_eq_getElem _ 0 h]
  exact List.getElem_mem h

private theorem pick_good_of {k : ℕ} (ht : 0 < pivot k) :
    allowed (terms k) (pivot k) (pick k) := by
  apply Nat.sInf_mem (s := {m | allowed (terms k) (pivot k) m})
  exact exists_allowed _ _ ht

private theorem terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hg := pick_good_of (ih (pivot k) (pivot_mem k))
    intro x hx
    rw [succ_terms, List.mem_append, List.mem_cons, List.mem_singleton] at hx
    rcases hx with hx | rfl | rfl
    · exact ih _ hx
    · exact hg.1
    · exact hg.2.2.1

private theorem pick_good (k : ℕ) : allowed (terms k) (pivot k) (pick k) :=
  pick_good_of (terms_pos k _ (pivot_mem k))

private theorem pick_mem (k : ℕ) : pick k ∈ terms (k + 1) := by simp [succ_terms]

private theorem pick_injective : Function.Injective pick := by
  have hne {i j : ℕ} (h : i < j) : pick i ≠ pick j := by
    intro heq
    exact (pick_good j).2.1 (heq ▸ mem_later h (pick_mem i))
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact (hne h heq).elim
  · exact h
  · exact (hne h heq.symm).elim

private theorem entry_stable {i k j : ℕ} (h : k ≤ j) (hi : i < (terms k).length) :
    (terms j).getD i 0 = (terms k).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [succ_terms, List.getD_append, ih]
    rw [length_terms] at hi ⊢
    omega

theorem pivot_eq_a (k : ℕ) : pivot k = a (k + 1) := by
  change (terms k).getD k 0 = (terms (k + 1)).getD ((k + 1) - 1) 0
  rw [Nat.add_sub_cancel, entry_stable (Nat.le_succ k) (by rw [length_terms]; omega)]

private theorem pivot_in_values (k : ℕ) : pivot k ∈ values := ⟨k, (pivot_eq_a k).symm⟩

theorem prefix_in_values {k x : ℕ} (hx : x ∈ terms k) : x ∈ values := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i, ?_⟩
  change a (i + 1) = x
  rw [← pivot_eq_a]
  have hii : i < (terms i).length := by rw [length_terms]; omega
  calc
    pivot i = (terms (max k i)).getD i 0 := (entry_stable (le_max_right k i) hii).symm
    _ = (terms k).getD i 0 := entry_stable (le_max_left k i) hi
    _ = x := (List.getD_eq_getElem _ 0 hi).trans hxi

/-- Steps where the translate of the pivot by m is absent from the old prefix. -/
def delayed (m : ℕ) : Set ℕ := {k | m ^^^ pivot k ∉ terms k}

private theorem small_pick_at {m k : ℕ} (hm : 0 < m) (hmiss : m ∉ terms (k + 1))
    (hd : k ∈ delayed m) : pick k ∈ Finset.Ico 2 m := by
  have hmp : m ≠ pivot k := fun h ↦ hmiss (h ▸ mem_later (Nat.le_succ k) (pivot_mem k))
  have hx : 0 < m ^^^ pivot k := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hmp
    calc
      m = (m ^^^ pivot k) ^^^ pivot k := (twice m (pivot k)).symm
      _ = pivot k := by rw [h, Nat.zero_xor]
  have hgood : allowed (terms k) (pivot k) m :=
    ⟨hm, fun hv ↦ hmiss (mem_later (Nat.le_succ k) hv), hx, hd,
      changes _ _ (terms_pos k _ (pivot_mem k))⟩
  have hle : pick k ≤ m := Nat.sInf_le (s := {z | allowed (terms k) (pivot k) z}) hgood
  have hm' : pick k ≠ m := fun h ↦ hmiss (h ▸ pick_mem k)
  have h1 : (1 : ℕ) ∈ terms k := mem_later (Nat.zero_le k) (by simp [terms])
  have hp1 : pick k ≠ 1 := fun h ↦ (pick_good k).2.1 (h ▸ h1)
  have hp0 := (pick_good k).1
  exact Finset.mem_Ico.mpr ⟨by omega, lt_of_le_of_ne hle hm'⟩

private theorem small_pick {m k : ℕ} (hm : 0 < m) (hmiss : m ∉ values)
    (hd : k ∈ delayed m) : pick k ∈ Finset.Ico 2 m :=
  small_pick_at hm (fun hv ↦ hmiss (prefix_in_values hv)) hd

/-- Every delayed partner charges a different even-position output in [2,m). -/
theorem delayed_finite {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    (delayed m).Finite := by
  have h := (Finset.Ico 2 m).finite_toSet.preimage pick_injective.injOn
  exact h.subset (fun _ hx ↦ small_pick hm hmiss hx)

private theorem card_picks {m : ℕ} (s : Finset ℕ)
    (hs : ∀ k ∈ s, pick k ∈ Finset.Ico 2 m) : s.card ≤ m - 2 := by
  have hsub : s.image pick ⊆ Finset.Ico 2 m := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hs k hk
  calc
    s.card = (s.image pick).card := (Finset.card_image_of_injective _ pick_injective).symm
    _ ≤ (Finset.Ico 2 m).card := Finset.card_le_card hsub
    _ = m - 2 := Nat.card_Ico _ _

theorem delayed_card_le {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ∈ delayed m) : s.card ≤ m - 2 :=
  card_picks s (fun k hk ↦ small_pick hm hmiss (hs k hk))

/-- A finite certificate for the occurrence of m by a specified prefix. -/
theorem forced_by_prefix {m K : ℕ} (hm : 0 < m) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k < K ∧ k ∈ delayed m) (hc : m - 2 < s.card) : m ∈ terms K := by
  by_contra hmiss
  apply hc.not_ge
  apply card_picks s
  intro k hk
  obtain ⟨hkK, hd⟩ := hs k hk
  exact small_pick_at hm (fun hv ↦ hmiss (mem_later hkK hv)) hd

/-- At most m-2 values that occur have a permanently absent m-XOR partner. -/
theorem missing_partners {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    ∃ E : Finset ℕ, E.card ≤ m - 2 ∧
      ∀ x ∈ values, x ∉ E → m ^^^ x ∈ values := by
  classical
  let d := (delayed_finite hm hmiss).toFinset
  have hd (k : ℕ) : k ∈ d ↔ k ∈ delayed m := Set.Finite.mem_toFinset _
  refine ⟨d.image pivot, Finset.card_image_le.trans (delayed_card_le hm hmiss d
    (fun k hk ↦ (hd k).mp hk)), ?_⟩
  rintro x ⟨k, hx⟩ hnot
  have he : pivot k = x := (pivot_eq_a k).trans hx
  by_contra hbad
  have hk : k ∈ delayed m := fun h ↦ hbad (he ▸ prefix_in_values h)
  exact hnot (Finset.mem_image.mpr ⟨k, (hd k).mpr hk, he⟩)

/-- Outside at most 2(m-2) points, toggling a missing value preserves membership
in the range in both directions. -/
theorem xor_preserves_outside_finite {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    ∃ F : Finset ℕ, F.card ≤ 2 * (m - 2) ∧
      ∀ x ∉ F, (x ∈ values ↔ m ^^^ x ∈ values) := by
  classical
  obtain ⟨E, hE, he⟩ := missing_partners hm hmiss
  refine ⟨E ∪ E.image (fun x ↦ m ^^^ x), ?_, ?_⟩
  · have him : (E.image (fun x ↦ m ^^^ x)).card ≤ E.card := Finset.card_image_le
    have hun := Finset.card_union_le E (E.image (fun x ↦ m ^^^ x))
    omega
  · intro x hx
    have hne : x ∉ E := fun h ↦ hx (Finset.mem_union_left _ h)
    have hnx : m ^^^ x ∉ E := fun h ↦ hx (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨m ^^^ x, h, by simp⟩))
    exact ⟨fun h ↦ he x h hne, fun h ↦ by simpa using he (m ^^^ x) h hnx⟩

/-- The dyadic occurrence result observed and previously checked by RoaringRagnar
in team note 664929. This argument only needs the fact of occurrence:
if B were absent, all entries would stay below B, contradicting injectivity
of the greedy picks. -/
theorem powers_in_values (e : ℕ) : 2 ^ e ∈ values := by
  cases e with
  | zero => exact prefix_in_values (k := 0) (by simp [terms])
  | succ e =>
    let B := 2 ^ (e + 1)
    have hB : 1 < B := by
      have hp : 0 < 2 ^ e := by positivity
      dsimp [B]
      rw [pow_succ]
      omega
    change B ∈ values
    by_contra hmiss
    have below (k : ℕ) : ∀ x ∈ terms k, x < B := by
      induction k with
      | zero => simpa [terms] using hB
      | succ k ih =>
        have ht : pivot k < B := ih _ (pivot_mem k)
        have hpartner : B ≤ B ^^^ pivot k := by
          by_contra! hh
          have hc : (B ^^^ pivot k) ^^^ pivot k < B := Nat.xor_lt_two_pow hh ht
          simp only [twice, lt_self_iff_false] at hc
        have hallowed : allowed (terms k) (pivot k) B :=
          ⟨by omega, fun hb ↦ hmiss (prefix_in_values hb), by omega,
            fun hb ↦ (ih _ hb).not_ge hpartner, changes _ _ (terms_pos k _ (pivot_mem k))⟩
        have hle : pick k ≤ B := Nat.sInf_le (s := {z | allowed (terms k) (pivot k) z}) hallowed
        have hlt : pick k < B := lt_of_le_of_ne hle
          (fun h ↦ hmiss (h ▸ prefix_in_values (pick_mem k)))
        intro x hx
        rw [succ_terms, List.mem_append, List.mem_cons, List.mem_singleton] at hx
        rcases hx with hx | rfl | rfl
        · exact ih _ hx
        · exact hlt
        · exact Nat.xor_lt_two_pow hlt ht
    have hinf := Set.infinite_range_of_injective pick_injective
    apply hinf
    apply (Finset.range B).finite_toSet.subset
    rintro _ ⟨k, rfl⟩
    exact Finset.mem_range.mpr (below (k + 1) _ (pick_mem k))

/-- A missing value has at most m-2 missing translates along *all* powers of
two. For 2^e > m, this translate is the ordinary integer 2^e + m. -/
theorem missing_dyadic_partners {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values)
    (s : Finset ℕ) (hs : ∀ e ∈ s, m ^^^ 2 ^ e ∉ values) : s.card ≤ m - 2 := by
  classical
  obtain ⟨E, hE, he⟩ := missing_partners hm hmiss
  have hsub : s.image (fun e ↦ 2 ^ e) ⊆ E := by
    intro y hy
    obtain ⟨e, hes, rfl⟩ := Finset.mem_image.mp hy
    by_contra hne
    exact hs e hes (he _ (powers_in_values e) hne)
  have hinj : Function.Injective (fun e : ℕ ↦ (2 : ℕ) ^ e) :=
    fun _ _ hh ↦ (Nat.pow_right_inj (by decide : 1 < 2)).mp hh
  calc
    s.card = (s.image (fun e ↦ 2 ^ e)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ E.card := Finset.card_le_card hsub
    _ ≤ m - 2 := hE

theorem xor_large_power {m e : ℕ} (h : m < 2 ^ e) : m ^^^ 2 ^ e = 2 ^ e + m := by
  have hp : 0 < 2 ^ e := by positivity
  have hq : (m ^^^ 2 ^ e) / 2 ^ e = 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt h, Nat.div_self hp, Nat.zero_xor]
  have hr : (m ^^^ 2 ^ e) % 2 ^ e = m := by
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt h, Nat.mod_self, Nat.xor_zero]
  have hd := Nat.mod_add_div (m ^^^ 2 ^ e) (2 ^ e)
  rw [hq, hr, Nat.mul_one, Nat.add_comm] at hd
  exact hd.symm

/-- Every permanently missing value has all sufficiently large ordinary
dyadic translates in the actual range. -/
theorem eventual_dyadic_translates {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    ∃ B : ℕ, ∀ e ≥ B, 2 ^ e + m ∈ values := by
  classical
  obtain ⟨E, _, he⟩ := missing_partners hm hmiss
  refine ⟨max m (E.sup id), ?_⟩
  intro e hB
  have hp : e < 2 ^ e := Nat.lt_two_pow_self
  have hme : m < 2 ^ e := ((le_max_left _ _).trans hB).trans_lt hp
  have hEe : E.sup id < 2 ^ e := ((le_max_right _ _).trans hB).trans_lt hp
  have hn : 2 ^ e ∉ E := fun hv ↦ hEe.not_ge (Finset.le_sup (f := id) hv)
  exact xor_large_power hme ▸ he _ (powers_in_values e) hn

/-- Any finite collection of missing values occurs simultaneously in all
sufficiently far dyadic translates. -/
theorem finite_pattern_of_holes (H : Finset ℕ) (hH : ∀ m ∈ H, 0 < m ∧ m ∉ values) :
    ∃ B : ℕ, ∀ e ≥ B, ∀ m ∈ H, 2 ^ e + m ∈ values := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert m H hm ih =>
    have hm' := hH m (Finset.mem_insert_self _ _)
    obtain ⟨B₁, h₁⟩ := eventual_dyadic_translates hm'.1 hm'.2
    obtain ⟨B₂, h₂⟩ := ih (fun x hx ↦ hH x (Finset.mem_insert_of_mem hx))
    refine ⟨max B₁ B₂, ?_⟩
    intro e he x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h₁ e ((le_max_left _ _).trans he)
    · exact h₂ e ((le_max_right _ _).trans he) _ hx

end A372032


namespace XorProgressions

theorem xor_concat {x k : ℕ} (h : x<2^k) (b : ℕ) : x ^^^ (b*2^k) = x+b*2^k := by
  have p := Nat.two_pow_pos k
  have q : (x ^^^ (b*2^k))/2^k = b := by rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt h,Nat.mul_div_cancel _ p,Nat.zero_xor]
  have r : (x ^^^ (b*2^k))%2^k = x := by rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt h,Nat.mul_mod_left,Nat.xor_zero]
  have c := Nat.mod_add_div (x ^^^ (b*2^k)) (2^k); rw [q,r,Nat.mul_comm] at c; exact c.symm

theorem large_idempotent_power {q : ℕ} (hq : 0<q) (lower : ℕ) :
    ∃ k : ℕ, 0<k ∧ lower<2^k ∧ (2^k)^2 ≡ 2^k [MOD q] := by
  let f (i : Fin (q+1)) : Fin q := ⟨2^i.val%q,Nat.mod_lt _ hq⟩
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have raw : ∃ a b : ℕ, a<b ∧ 2^b ≡ 2^a [MOD q] := by
    have vv : u.val≠v.val := fun h => ne (Fin.ext h)
    have h : 2^u.val ≡ 2^v.val [MOD q] := congrArg Fin.val e
    rcases lt_or_gt_of_ne vv with lt|lt
    · exact ⟨_,_,lt,h.symm⟩
    · exact ⟨_,_,lt,h⟩
  obtain ⟨a,b,ab,start⟩ := raw
  let p := b-a
  have pp : 0<p := by dsimp [p]; omega
  have period (n : ℕ) (hn : a≤n) : 2^(n+p) ≡ 2^n [MOD q] := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := start.mul_right (2^t)
    rw [← pow_add,← pow_add] at h
    simpa only [show a+t+p=b+t by dsimp [p]; omega] using h
  have iter (n t : ℕ) (hn : a≤n) : 2^(n+t*p) ≡ 2^n [MOD q] := by
    induction t with
    | zero => simp [Nat.ModEq]
    | succ t ih => rw [Nat.add_mul,one_mul,← Nat.add_assoc]; exact (period _ (by omega)).trans ih
  let k := (a+lower+1)*p
  have size : a+lower+1≤k := Nat.le_mul_of_pos_right _ pp
  refine ⟨k,by omega,lt_trans (by omega : lower<k) (Nat.lt_two_pow_self),?_⟩
  have h := iter k (a+lower+1) (by omega)
  change 2^(k+k) ≡ 2^k [MOD q] at h
  simpa [pow_two,pow_add] using h

private theorem iter_same {q Q : ℕ} (h : Q^2 ≡ Q [MOD q]) {j : ℕ} (hj : 0<j) : Q^j ≡ Q [MOD q] := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  clear hj
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih => rw [pow_succ]; exact (ih.mul_right Q).trans (by simpa [pow_two] using h)

/-- Any finite succession of translations by missing values preserves all
    sufficiently large powers of two in the range. -/
theorem dyadic_word (S : Set ℕ) (power : ∀k : ℕ, 2^k ∈ S)
    (near : ∀ m : ℕ, 0 < m → m∉S → ∃ K : ℕ, ∀ x≥K, x∈S → x ^^^ m∈S)
    (word : List ℕ) (miss : ∀m∈word, 0 < m ∧ m∉S) :
    ∃ K : ℕ, ∀ k≥K, (2^k ^^^ word.foldr (· ^^^ ·) 0) ∈ S := by
  induction word with
  | nil => exact ⟨0,fun k _ => by simpa using power k⟩
  | cons m l ih =>
    obtain ⟨K,ok⟩ := ih (fun i hi => miss i (List.mem_cons_of_mem _ hi))
    have mh := miss m (List.mem_cons_self ..)
    obtain ⟨T,step⟩ := near m mh.1 mh.2
    let v := l.foldr (· ^^^ ·) 0
    refine ⟨max K (max T v),?_⟩; intro k bound
    have large : max T v<2^k := lt_of_le_of_lt (by omega : max T v≤k) Nat.lt_two_pow_self
    have add : 2^k ^^^ v = v+2^k := by simpa [Nat.xor_comm] using xor_concat (k:=k) (x:=v) (by omega) 1
    have h := step (2^k ^^^ v) (by rw [add]; omega) (ok k (by omega))
    simpa [v,Nat.xor_assoc,Nat.xor_left_comm,Nat.xor_comm] using h

set_option maxHeartbeats 800000 in
/-- No tail of an arithmetic progression can be disjoint from such a set. -/
theorem profinite_density (S : Set ℕ) (power : ∀k : ℕ, 2^k ∈ S)
    (near : ∀ m : ℕ, 0 < m → m∉S → ∃ K : ℕ, ∀ x≥K, x∈S → x ^^^ m∈S)
    {q : ℕ} (hq : 0<q) (r N : ℕ) : ∃ x∈S, N<x ∧ x ≡ r [MOD q] := by
  by_contra! no
  have absent (x : ℕ) (large : N<x) (res : x ≡ r [MOD q]) : x∉S := fun xs => no x xs large res
  let m := r+q*(N+1)
  have mlarge : N< m := by dsimp [m]; have := Nat.le_mul_of_pos_left (N+1) hq; omega
  have mr : m ≡ r [MOD q] := by simp [m,Nat.ModEq]
  obtain ⟨k,hk,hlarge,idem⟩ := large_idempotent_power hq (m+q+1)
  let Q := 2^k
  let b := 2^(k-1)-1
  have T : 2*b+2=Q := by
    have h : Q = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hk]
    have := Nat.two_pow_pos (k-1); dsimp [b]; omega
  change m+q+1<Q at hlarge
  change Q^2 ≡ Q [MOD q] at idem
  let C := m+(q-(b*Q)%q)
  let u := C+b*Q
  let v := C+b*Q^2
  have ch : C<Q := by dsimp [C]; omega
  have rm := Nat.mod_lt (b*Q) hq
  have decomp := Nat.mod_add_div (b*Q) q
  have cu : u=m+q*(1+(b*Q)/q) := by dsimp [u,C]; rw [Nat.mul_add,Nat.mul_one]; omega
  have ur : u ≡ r [MOD q] := by rw [cu]; exact (show m+q*(1+(b*Q)/q) ≡ m [MOD q] by simp [Nat.ModEq]).trans mr
  have vr : v ≡ r [MOD q] := ((idem.mul_left b).add_left C).trans ur
  have ul : N<u := by dsimp [u,C]; omega
  have vl : N<v := by dsimp [v,C]; omega
  have m0 := absent m mlarge mr; have u0 := absent u ul ur; have v0 := absent v vl vr
  have word : ∀w∈[m,u,v],0<w ∧ w∉S := by
    intro w hw; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> first | exact ⟨by omega,m0⟩ | exact ⟨by omega,u0⟩ | exact ⟨by omega,v0⟩
  obtain ⟨K,occ⟩ := dyadic_word S power near [m,u,v] word
  have ux : u=C ^^^ (b*Q) := (xor_concat ch b).symm
  have vx : v=C ^^^ (b*Q^2) := by
    have h := xor_concat ch (b*Q); simpa [v,pow_two,Nat.mul_assoc] using h.symm
  let mask := m+b*Q+b*Q^2
  have low : m+b*Q<Q^2 := by
    have hb : b+1≤Q := by omega
    calc
      _ < Q+b*Q := Nat.add_lt_add_right (by omega) _
      _ = (b+1)*Q := by ring
      _ ≤ Q^2 := by simpa [pow_two] using Nat.mul_le_mul_right Q hb
  have bits : [m,u,v].foldr (· ^^^ ·) 0=mask := by
    change m ^^^ (u ^^^ (v ^^^ 0))=mask
    rw [Nat.xor_zero,ux,vx]
    have swap (i j : ℕ) : (C ^^^ i) ^^^ (C ^^^ j) = i ^^^ j := by simp [Nat.xor_left_comm,Nat.xor_assoc]
    rw [swap,← Nat.xor_assoc,xor_concat (k:=k) (x:=m) (by omega) b]
    have kk : Q^2=2^(k*2) := (pow_mul _ _ _).symm
    unfold mask; rw [kk] at low ⊢; exact xor_concat low b
  let j := K+mask+1
  have bound : j ≤ k*j := Nat.le_mul_of_pos_left j hk
  have g := occ (k*j) (by dsimp [j] at *; omega)
  rw [bits] at g
  have big : mask <2^(k*j) := lt_trans (by dsimp [j] at *; omega : mask<k*j) Nat.lt_two_pow_self
  have cat : 2^(k*j) ^^^ mask = mask + 2^(k*j) := by simpa [Nat.xor_comm] using xor_concat big 1
  rw [cat,pow_mul] at g
  have idemj : Q^j ≡ Q [MOD q] := iter_same idem (by dsimp [j]; omega)
  have last : m+(2*b+1)*Q ≡ m [MOD q] := by
    apply Nat.ModEq.add_right_cancel' Q
    have e : m+(2*b+1)*Q+Q=m+Q^2 := calc
      _ = m+(2*b+2)*Q := by ring
      _ = _ := by rw [T]; ring
    rw [e]; exact idem.add_left m
  have result : mask+Q^j ≡ r [MOD q] := by
    calc
      _ ≡ (m+b*Q)+b*Q+Q [MOD q] := ((idem.mul_left b).add_left _).add idemj
      _ = m+(2*b+1)*Q := by ring
      _ ≡ r [MOD q] := last.trans mr
  exact absent (mask+Q^j) (by dsimp [mask]; omega) result g

end XorProgressions

namespace A372032
open OMA.S_oeis_a372032

private theorem partners_above (m : ℕ) (hm : 0 < m) (miss : m ∉ values) :
    ∃ K : ℕ, ∀ x≥K, x∈values → x ^^^ m∈values := by
  obtain ⟨E,_,ok⟩ := missing_partners hm miss
  refine ⟨E.sup id+1,?_⟩; intro x large mem
  have ne : x∉E := fun h => (by have := Finset.le_sup (f:=id) h; change x≤E.sup id at this; omega)
  simpa only [Nat.xor_comm x m] using ok x mem ne

/-- The greedy sequence attains arbitrarily large members of every arithmetic progression. -/
theorem every_progression {q : ℕ} (hq : 0<q) (r N : ℕ) :
    ∃ i : ℕ, N < a (i+1) ∧ a (i+1) ≡ r [MOD q] := by
  obtain ⟨x,⟨i,rfl⟩,hi,hq'⟩ := XorProgressions.profinite_density values powers_in_values partners_above hq r N
  exact ⟨i,hi,hq'⟩

end A372032


namespace XorProgressions

/-- Nim addition is bounded above by ordinary addition. -/
theorem xor_le_sum (x y : ℕ) : x ^^^ y ≤ x+y := by
  by_cases z : x+y=0
  · have hx : x=0 := by omega
    have hy : y=0 := by omega
    simp [hx,hy]
  have below := xor_le_sum (x/2) (y/2)
  have div : (x ^^^ y)/2 = (x/2) ^^^ (y/2) := Nat.xor_div_two
  have mod : (x ^^^ y)%2 = (x%2) ^^^ (y%2) := by simpa using Nat.xor_mod_two_pow (a:=x) (b:=y) (n:=1)
  have low : (x%2) ^^^ (y%2) ≤ x%2 + y%2 := by
    have first := Nat.mod_two_eq_zero_or_one x; have second := Nat.mod_two_eq_zero_or_one y
    rcases first with a|a <;> rcases second with b|b <;> rw [a,b] <;> decide
  omega
termination_by x+y
decreasing_by omega

def Syndetic (T : Set ℕ) : Prop := ∃ L : ℕ, ∀ n : ℕ, ∃ x∈T, n≤x ∧ x≤n+L

def NearPeriod (S : Set ℕ) (u : ℕ) : Prop := ∃ K : ℕ, ∀ x≥K, (x∈S ↔ x ^^^ u∈S)

theorem period_xor {S : Set ℕ} {u v : ℕ} (a : NearPeriod S u) (b : NearPeriod S v) : NearPeriod S (u ^^^ v) := by
  obtain ⟨K,h⟩ := a; obtain ⟨J,g⟩ := b
  refine ⟨max K (J+u),?_⟩; intro x large
  have add := xor_le_sum (x ^^^ u) u; simp only [Nat.xor_xor_cancel_right] at add
  simpa only [Nat.xor_assoc] using (h x (by omega)).trans (g (x ^^^ u) (by omega))

private theorem idempotent_odd {q : ℕ} (odd : Odd q) (L : ℕ) : ∃ k : ℕ, 0<k ∧ L<2^k ∧ 2^k ≡ 1 [MOD q] := by
  have hq : 0<q := by obtain ⟨j,hj⟩ := odd; omega
  obtain ⟨k,hk,hb,eq⟩ := large_idempotent_power hq L
  have cp := (Nat.coprime_two_right.mpr odd).pow_right k
  refine ⟨k,hk,hb,Nat.ModEq.cancel_left_of_coprime cp ?_⟩
  simpa only [pow_two,mul_one] using eq

/-- If an odd residue class has arbitrarily long gaps, XOR by the difference
    of any two congruent low-bit patterns preserves membership off a finite set. -/
private theorem period_of_congruent {S : Set ℕ} {q r x y : ℕ} (odd : Odd q)
    (holes : ∀u : ℕ, 0<u → u∉S → NearPeriod S u)
    (gap : ¬Syndetic {n | n∈S ∧ n ≡ r [MOD q]}) (xy : x ≡ y [MOD q]) : NearPeriod S (x ^^^ y) := by
  have hq : 0<q := Nat.pos_of_ne_zero (fun e => by simp [e] at odd)
  obtain ⟨k,_,large,id⟩ := idempotent_odd odd (max x y)
  let B:=2^k
  let c:=r+(q-x%q)
  let stride:=q*B
  have stride_pos : 0<stride := Nat.mul_pos hq (Nat.two_pow_pos k)
  have cx : c+x ≡ r [MOD q] := by
    have div := Nat.mod_add_div x q; have le := Nat.mod_lt x hq
    have eq : c+x = r+q*(1+x/q) := by dsimp [c]; rw [Nat.mul_add,Nat.mul_one]; omega
    rw [eq]; simp [Nat.ModEq]
  rw [Syndetic] at gap; push Not at gap
  obtain ⟨N,hn⟩ := gap (B*c+stride+max x y)
  let top := B*(c+q*(N/stride+1))
  have form : top = B*c+stride*(N/stride)+stride := by dsimp [top,stride]; ring
  have floor := Nat.mod_add_div N stride; have rem := Nat.mod_lt N stride_pos
  have above : N<top := by omega
  have base : top ≡ c [MOD q] := by
    have h := id.mul_right (c+q*(N/stride+1)); exact h.trans (by simp [Nat.ModEq])
  have rx : top+x ≡ r [MOD q] := (base.add_right x).trans cx
  have ry : top+y ≡ r [MOD q] := (base.add xy.symm).trans cx
  have gx : top+x∉S := fun mem => (by have := hn (top+x) ⟨mem,rx⟩ (by omega); omega)
  have gy : top+y∉S := fun mem => (by have := hn (top+y) ⟨mem,ry⟩ (by omega); omega)
  have P := period_xor (holes _ (by omega) gx) (holes _ (by omega) gy)
  have ux : x ^^^ top = top+x := by
    simpa [top,B,Nat.mul_comm,Nat.add_comm] using xor_concat (x:=x) (k:=k) (by omega) (c+q*(N/stride+1))
  have uy : y ^^^ top = top+y := by
    simpa [top,B,Nat.mul_comm,Nat.add_comm] using xor_concat (x:=y) (k:=k) (by omega) (c+q*(N/stride+1))
  rw [← ux,← uy] at P; simpa [Nat.xor_assoc,Nat.xor_left_comm,Nat.xor_comm] using P

/-- A missing run inside an odd arithmetic progression forces all fixed XOR
    translations to be eventual symmetries of the range. -/
theorem odd_gap_all_periods {S : Set ℕ} {q r : ℕ} (odd : Odd q)
    (holes : ∀u : ℕ, 0<u → u∉S → NearPeriod S u)
    (gap : ¬Syndetic {n | n∈S ∧ n ≡ r [MOD q]}) : ∀z, NearPeriod S z := by
  have same {x y : ℕ} (h : x ≡ y [MOD q]) := period_of_congruent (r:=r) odd holes gap h
  obtain ⟨k,hk,_,id⟩ := idempotent_odd odd 2
  have step (i : ℕ) : NearPeriod S (2^(i+1)) := by
    let a:=2^i; let b:=2^(i+k)
    have xy : a ≡ b [MOD q] := by
      dsimp [a,b]; rw [pow_add]; simpa using (id.mul_left (2^i)).symm
    have xlt : a<b := Nat.pow_lt_pow_right (by decide) (by omega)
    have bcore : a ^^^ b = a+b := by simpa [a,b] using xor_concat (x:=a) (k:=i+k) xlt 1
    have congr : a+b ≡ 2^(i+1) [MOD q] := by
      rw [pow_succ]; simpa [a,Nat.mul_two] using (xy.symm.add_left a)
    have p := period_xor (same xy) (same congr)
    rw [bcore] at p; simpa [Nat.xor_assoc] using p
  have powers (i : ℕ) : NearPeriod S (2^i) := by
    cases i with
    | zero =>
      obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have p := period_xor (step t) (same id)
      rw [e] at p; simpa [Nat.xor_assoc] using p
    | succ i => exact step i
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases zero : z=0
    · subst z; exact ⟨0,fun _ _ => by simp⟩
    let i:=Nat.log2 z
    let d:=2^i
    have low : d≤z := Nat.log2_self_le zero
    have high : z<2*d := by simpa [d,i,pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=z))
    let rem:=z-d
    have small : rem<d := by dsimp [rem]; omega
    have strict : rem<z := by dsimp [rem]; have := Nat.two_pow_pos i; omega
    have p := period_xor (ih rem strict) (powers i)
    have join : rem ^^^ d=z := by simpa [d,rem,Nat.sub_add_cancel low] using xor_concat (x:=rem) (k:=i) small 1
    rwa [join] at p

end XorProgressions


namespace XorProgressions

/-- At least `k` distinct members occur below `C*(k+1)`, uniformly in `k`. -/
def LinearSupply (S : Set ℕ) : Prop := ∃ C : ℕ, 0<C ∧ ∀ k : ℕ,
  ∃ E : Finset ℕ, k ≤ E.card ∧ ∀ x∈E, x∈S ∧ x≤C*(k+1)

private theorem syndetic_supply {S : Set ℕ} (h : Syndetic S) : LinearSupply S := by
  obtain ⟨L,step⟩ := h
  choose f mem lb ub using (fun i : ℕ => step ((L+1)*i))
  have mono : StrictMono f := by
    intro i j ij
    have bound := Nat.mul_le_mul_left (L+1) (show i+1≤j by omega)
    rw [Nat.mul_add,Nat.mul_one] at bound; have := ub i; have := lb j; omega
  refine ⟨L+1,by omega,?_⟩; intro k
  refine ⟨(Finset.range k).image f,?_,?_⟩
  · simp [Finset.card_image_of_injective _ mono.injective]
  · rintro x hx; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have le := Nat.mul_le_mul_left (L+1) (Finset.mem_range.mp hj).le
    have b := ub j; refine ⟨mem j,?_⟩; rw [Nat.mul_add,Nat.mul_one]; omega

private theorem same_block {S : Set ℕ} (per : ∀u, NearPeriod S u) (k : ℕ) :
    ∃ M : ℕ, ∀ b : ℕ, M ≤ b*2^k → ∀x y : ℕ, x < 2^k → y<2^k →
       (b*2^k+x∈S ↔ b*2^k+y∈S) := by
  choose K ok using per
  refine ⟨(Finset.range (2^k)).sup K,?_⟩; intro b bound x y hx hy
  have mask := Nat.xor_lt_two_pow hx hy
  have small := Finset.le_sup (f:=K) (Finset.mem_range.mpr mask)
  have h := ok (x ^^^ y) (b*2^k+x) (by omega)
  have repr (i : ℕ) (hi : i<2^k) : b*2^k+i = (b*2^k) ^^^ i := by
    simpa [Nat.add_comm,Nat.xor_comm] using (xor_concat hi b).symm
  simpa only [repr x hx,repr y hy,Nat.xor_assoc,Nat.xor_xor_cancel_left] using h

private theorem supply_from_periods {S : Set ℕ} (per : ∀u, NearPeriod S u) (supply : LinearSupply S)
    {q : ℕ} (hq : 0<q) (r : ℕ) : LinearSupply {n | n∈S ∧ n ≡ r [MOD q]} := by
  classical
  obtain ⟨C,cpos,stock⟩ := supply
  let B:=2^q
  have Bpos : 0<B := Nat.two_pow_pos _
  have width : q<B := Nat.lt_two_pow_self
  obtain ⟨M,uniform⟩ := same_block per q
  let base (x : ℕ) := (x/B)*B
  let offset (x : ℕ) := (r%q+(q-base x%q))%q
  let hit (x : ℕ) := base x+offset x
  have small (x : ℕ) : offset x < B := (Nat.mod_lt _ hq).trans width
  have div (x : ℕ) : hit x/B=x/B := by
    unfold hit base; rw [Nat.mul_comm (x/B) B,Nat.mul_add_div Bpos,Nat.div_eq_of_lt (small x),Nat.add_zero]
  have congr (x : ℕ) : hit x ≡ r [MOD q] := by
    let T:=base x
    change (T + (r%q+(q-T%q))%q)%q=r%q
    have lt := Nat.mod_lt T hq
    have e : T%q + (r%q+(q-T%q)) = r%q+q := by omega
    rw [Nat.add_mod_mod,← Nat.mod_add_mod T q (r%q+(q-T%q)),e,Nat.add_mod_right,Nat.mod_mod]
  let L:=M+B
  refine ⟨C*(L+B+1)+B,by positivity,?_⟩; intro k
  obtain ⟨F,card,ok⟩ := stock (L+B*k)
  let P:=F \ Finset.range L
  let T:=P.image hit
  have count : B*k≤P.card := by
    have sz := Finset.card_le_card_sdiff_add_card (s:=F) (t:=Finset.range L)
    rw [Finset.card_range] at sz; change F.card ≤ P.card+L at sz; omega
  have inject : P.card ≤ (T ×ˢ Finset.range B).card := by
    apply Finset.card_le_card_of_injOn (fun x => (hit x,x%B))
    · intro x hx; exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_range.mpr (Nat.mod_lt _ Bpos)⟩
    · intro x _ y _ eq
      have first := congrArg Prod.fst eq; have second := congrArg Prod.snd eq
      change hit x=hit y at first; change x%B=y%B at second
      have ed := congrArg (· / B) first; rw [div,div] at ed
      have e := Nat.mod_add_div x B; rw [ed,second,Nat.mod_add_div] at e; exact e.symm
  rw [Finset.card_product,Finset.card_range,Nat.mul_comm] at inject
  refine ⟨T, Nat.le_of_mul_le_mul_left (count.trans inject) Bpos,?_⟩
  intro t ht; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hf,hr⟩ := Finset.mem_sdiff.mp hx
  have low : L≤x := Nat.le_of_not_gt (fun h => hr (Finset.mem_range.mpr h))
  have rem := Nat.mod_lt x Bpos
  have orig : base x+x%B=x := by dsimp [base]; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have start : M≤base x := by dsimp [L] at low; omega
  have h := uniform (x/B) start (x%B) (offset x) rem (small x)
  change base x+x%B∈S ↔ hit x∈S at h; rw [orig] at h
  obtain ⟨inS,xb⟩ := ok x hf
  refine ⟨⟨h.mp inS,congr x⟩,?_⟩
  have upper : hit x ≤ x+B := by dsimp [hit]; have := small x; omega
  have pad : L+B*k+1 ≤ (L+B+1)*(k+1) := by nlinarith [Nat.zero_le (L*k)]
  have le := Nat.mul_le_mul_left C pad
  have b := Nat.le_mul_of_pos_right B (Nat.succ_pos k)
  calc
    hit x ≤ C*((L+B+1)*(k+1))+B*(k+1) := upper.trans (Nat.add_le_add (xb.trans le) b)
    _ = _ := by ring

/-- In every odd residue class the range has positive lower asymptotic density,
    given a linear supply of distinct elements and the missing-XOR-partner property. -/
theorem odd_linear_supply {S : Set ℕ} (supply : LinearSupply S)
    (holes : ∀u : ℕ, 0<u → u∉S → NearPeriod S u) {q : ℕ} (odd : Odd q) (r : ℕ) :
    LinearSupply {n | n∈S ∧ n ≡ r [MOD q]} := by
  by_cases s : Syndetic {n | n∈S ∧ n ≡ r [MOD q]}
  · exact syndetic_supply s
  · have hq : 0<q := by obtain ⟨j,hj⟩ := odd; omega
    exact supply_from_periods (odd_gap_all_periods odd holes s) supply hq r

end XorProgressions
namespace A372032
open OMA.S_oeis_a372032 XorProgressions

private theorem small_greedy (k : ℕ) : pick k ≤ 4*(k+1) := by
  let L:=terms k
  let used:=insert 0 L.toFinset
  let banned:=used ∪ used.image (fun i => i ^^^ pivot k)
  have cap : used.card ≤ 2*k+2 := by
    have bound := Finset.card_insert_le 0 L.toFinset
    have len := List.toFinset_card_le L
    rw [show L.length=2*k+1 from length_terms k] at len; dsimp [used]; omega
  have size := Finset.card_union_le used (used.image (fun i => i ^^^ pivot k))
  have im := Finset.card_image_le (s:=used) (f:=fun i => i ^^^ pivot k)
  have more : banned.card < (Finset.range (4*(k+1)+1)).card := by rw [Finset.card_range]; dsimp [banned]; omega
  obtain ⟨m,hm,free⟩ := Finset.exists_mem_notMem_of_card_lt_card more
  have ch : m ∉ used := fun h => free (Finset.mem_union_left _ h)
  have cp : m ^^^ pivot k ∉ used := fun h => free (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,by simp⟩))
  simp only [used,Finset.mem_insert,List.mem_toFinset,not_or] at ch cp
  have feasible : allowed L (pivot k) m := ⟨Nat.pos_of_ne_zero ch.1,ch.2,Nat.pos_of_ne_zero cp.1,cp.2,changes _ _ (terms_pos k _ (pivot_mem k))⟩
  have min : pick k ≤ m := Nat.sInf_le (s:={m : ℕ | allowed L (pivot k) m}) feasible
  exact min.trans (Finset.mem_range_succ_iff.mp hm)

private theorem children (k : ℕ) : pivot (2*k+1) = pick k ∧ pivot (2*k+2)=pick k ^^^ pivot k := by
  have first := entry_stable (i:=2*k+1) (k:=k+1) (j:=2*k+1) (by omega) (by rw [length_terms]; omega)
  have second := entry_stable (i:=2*k+2) (k:=k+1) (j:=2*k+2) (by omega) (by rw [length_terms]; omega)
  rw [succ_terms k,List.getD_append_right _ _ _ _ (by rw [length_terms] <;> omega),length_terms] at first second
  exact ⟨by simpa [pivot] using first,by simpa [pivot] using second⟩

/-- The value at positive index `j` is at most `4*j`. -/
theorem index_bound (k : ℕ) : a (k+1) ≤ 4*(k+1) := by
  rw [← pivot_eq_a]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases zero : k=0
    · subst k; decide
    let j:=(k-1)/2
    have hj : j<k := by dsimp [j]; omega
    obtain first|second : k=2*j+1 ∨ k=2*j+2 := by dsimp [j]; omega
    · rw [first,(children j).1]; have := small_greedy j; omega
    · rw [second,(children j).2]; have := xor_le_sum (pick j) (pivot j); have := small_greedy j; have := ih j hj; omega

private theorem range_supply : LinearSupply values := by
  refine ⟨4,by decide,?_⟩; intro k
  refine ⟨(Finset.range k).image pick,?_,?_⟩
  · simp [Finset.card_image_of_injective _ pick_injective]
  · intro x hx; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨prefix_in_values (pick_mem j), (small_greedy j).trans (Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hj; omega))⟩

private theorem range_near (m : ℕ) (hm : 0 < m) (miss : m ∉ values) : NearPeriod values m := by
  obtain ⟨E,_,ok⟩ := xor_preserves_outside_finite hm miss
  refine ⟨E.sup id+1,?_⟩; intro x large
  have ne : x∉E := fun h => (by have := Finset.le_sup (f:=id) h; change x≤E.sup id at this; omega)
  simpa only [Nat.xor_comm x m] using ok x ne

/-- In every residue class of every positive odd modulus, the range has
    positive lower asymptotic density as a subset of the natural numbers. -/
theorem odd_progression_density {q : ℕ} (odd : Odd q) (r : ℕ) :
    LinearSupply {n | n∈ values ∧ n ≡ r [MOD q]} := odd_linear_supply range_supply range_near odd r

end A372032

namespace A372032
open OMA.S_oeis_a372032

/-- Every first positive modular hit exists. If `m` is missing, its first
    modular hit has index at least `(q+m)/4` for each `q>m`. -/
theorem missing_hit_lower {m q : ℕ} (h : m∉values) (hm : 0 < m) (hq : m<q) :
    q+m ≤ 4*sInf {j : ℕ | 0 < j ∧ a j ≡ m [MOD q]} := by
  obtain ⟨i,_,res⟩ := every_progression (by omega : 0<q) m 0
  let U := {j : ℕ | 0 < j ∧ a j ≡ m [MOD q]}
  have mem : sInf U ∈ U := Nat.sInf_mem ⟨i+1, Nat.succ_pos _,res⟩
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero mem.1.ne'
  have mod : a (sInf U) % q=m := Eq.trans mem.2 (Nat.mod_eq_of_lt hq)
  have ne : a (sInf U) ≠ m := fun ha => h ⟨j,by rwa [e] at ha⟩
  have le : q≤a (sInf U) := le_of_not_gt (fun hl => ne ((Nat.mod_eq_of_lt hl).symm.trans mod))
  have div := Nat.mod_add_div (a (sInf U)) q; rw [mod] at div
  have ge := Nat.le_mul_of_pos_right q (Nat.div_pos le (by omega))
  have bound : a (sInf U) ≤ 4*(sInf U) := by rw [e]; exact index_bound _
  change q+m≤4*(sInf U); omega

end A372032

open OMA.S_oeis_a372032 in
theorem OMA.solution : OMA.R_oeis_a372032_R2.H2 := by
  intro m q hm hq
  obtain ⟨k,_,res⟩ := A372032.every_progression (by omega : 0<q) m 0
  let U := {j : ℕ | 0 < j ∧ a j ≡ m [MOD q]}
  have mem : sInf U ∈ U := Nat.sInf_mem ⟨k+1,Nat.succ_pos _,res⟩
  refine ⟨mem.1,mem.2,?_⟩
  change a (sInf U) ≤ 4*sInf U
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero mem.1.ne'; rw [e]; exact A372032.index_bound i
