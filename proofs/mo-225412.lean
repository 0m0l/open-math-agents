import OMAStatements.S_mo_225412

open Set Cardinal Topology TopologicalSpace Metric

namespace OMA.Mo225412

abbrev Word := Σ l : ℕ, Fin l → Fin 2

lemma prepend_digits {n : ℕ} (a : Fin n → Fin 2) (z : ℕ → Fin 2) :
    Real.ofDigits (fun k => if hk : k < n then a ⟨k,hk⟩ else z (k-n)) =
      (∑ k : Fin n, (a k : ℕ) * ((2 : ℝ) ^ (k.val+1))⁻¹) + ((2 : ℝ)^n)⁻¹ * Real.ofDigits z := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ n, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    simp [Real.ofDigitsTerm, k.isLt]
  · congr 1
    apply congrArg Real.ofDigits
    funext k
    have hk : ¬ k+n < n := by omega
    simp [hk]

lemma uniform_word (U : Set ℝ) (hu : IsOpen U) (hd : Dense U) (n : ℕ) :
    ∃ w : Word, ∀ x : ℕ → Fin 2, (∀ i : Fin w.1, x (n+i) = w.2 i) → Real.ofDigits x ∈ U := by
  let A (a : Fin n → Fin 2) : ℝ := ∑ k : Fin n, (a k : ℕ) * ((2 : ℝ) ^ (k.val+1))⁻¹
  let c : ℝ := ((2 : ℝ)^n)⁻¹
  have hc : 0 < c := by positivity
  let G (a : Fin n → Fin 2) := (fun t : ℝ => A a + c*t) ⁻¹' U
  have ho (a) : IsOpen (G a) := hu.preimage (by fun_prop)
  have hden (a) : Dense (G a) := by
    have hh : IsOpenMap (fun t : ℝ => A a + c*t) :=
      (isOpenMap_add_left (A a)).comp (OrderIso.mulLeft₀ c hc).toHomeomorph.isOpenMap
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨t, ht, z, hz, rfl⟩ := hd.exists_mem_open (hh V hV) (hVne.image _)
    exact ⟨z,hz,ht⟩
  obtain ⟨t, ht, hti⟩ := (dense_iInter_of_isOpen ho hden).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show (0:ℝ)<1 by norm_num))
  obtain ⟨z, _, hzt⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) (Ioo_subset_Icc_self hti)
  have hzo : z ∈ Real.ofDigits ⁻¹' (⋂ a, G a) := by simpa only [mem_preimage,hzt] using ht
  have hOp : IsOpen (Real.ofDigits (b := 2) ⁻¹' (⋂ a, G a)) := (isOpen_iInter_of_finite ho).preimage Real.continuous_ofDigits
  obtain ⟨V, ⟨y,m,rfl⟩, hzm, hsub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 2)).exists_subset_of_mem_open hzo hOp
  refine ⟨⟨m, fun i => z i⟩, ?_⟩
  intro x hx
  let a : Fin n → Fin 2 := fun i => x i
  let v : ℕ → Fin 2 := fun i => x (n+i)
  have hv : v ∈ PiNat.cylinder y m := fun i hi => (hx ⟨i,hi⟩).trans (hzm i hi)
  have hv' : Real.ofDigits v ∈ G a := mem_iInter.mp (hsub hv) a
  have he : (fun k => if hk : k < n then a ⟨k,hk⟩ else v (k-n)) = x := by
    funext k
    split
    · rfl
    · have hkk : n+(k-n)=k := by omega
      simp [v,hkk]
  rw [← he, prepend_digits]
  exact hv'

lemma real_range_small (h : ∀ s : Set ℝ, Cardinal.mk ↥s = Cardinal.aleph 1 → IsMeagre s)
    {ι : Type} (hi : Cardinal.mk ι ≤ Cardinal.aleph 1) (f : ι → ℝ) : IsMeagre (range f) := by
  have H := (Cardinal.mk_range_le (f := f)).trans hi
  by_cases he : Cardinal.mk ↥(range f) = Cardinal.aleph 1
  · exact h _ he
  · have hc : Cardinal.mk ↥(range f) ≤ Cardinal.aleph0 := by
      by_contra! hlt
      exact he (le_antisymm H (Cardinal.aleph_one_le_iff.mpr hlt))
    have : Countable ↥(range f) := Cardinal.mk_le_aleph0_iff.mp hc
    have hm := isMeagre_iUnion (f := fun k : ↥(range f) => ({k.val} : Set ℝ))
      (fun k => (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton (x := k.val))).isMeagre)
    exact hm.mono (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, rfl⟩)

lemma avoid_words {ι : Type} (x : ι → ℕ → Fin 2)
    (hm : IsMeagre (range (fun i => Real.ofDigits (x i)))) :
    ∃ w : ℕ → Word, ∀ i, ∃ N : ℕ, ∀ n ≥ N, ¬ ∀ k : Fin (w n).1, x i (n+k) = (w n).2 k := by
  classical
  obtain ⟨S,hS,hSc,hcov⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hm
  let E := S.enumerateCountable hSc ∅
  let C (n : ℕ) : Set ℝ := if E n ∈ S then closure (E n) else ∅
  have hC (n : ℕ) : IsOpen (C n)ᶜ ∧ Dense (C n)ᶜ := by
    apply isClosed_isNowhereDense_iff_compl.mp
    by_cases he : E n ∈ S
    · simpa [C,he] using And.intro (isClosed_closure (s := E n)) (hS _ he).closure
    · simp [C,he]
  let D (n : ℕ) : Set ℝ := ⋂ j : Fin (n+1), (C j)ᶜ
  have hD (n : ℕ) : IsOpen (D n) ∧ Dense (D n) :=
    ⟨isOpen_iInter_of_finite (fun j => (hC j).1), dense_iInter_of_isOpen (fun j => (hC j).1) (fun j => (hC j).2)⟩
  choose w hw using fun n => uniform_word (D n) (hD n).1 (hD n).2 n
  refine ⟨w, ?_⟩
  intro i
  obtain ⟨s,hs,his⟩ := mem_sUnion.mp (hcov (mem_range_self i))
  obtain ⟨N,hN⟩ := S.subset_range_enumerate hSc ∅ hs
  refine ⟨N, fun n hn hmatch => ?_⟩
  have habs := mem_iInter.mp (hw n (x i) hmatch) (⟨N, by omega⟩ : Fin (n+1))
  apply habs
  change Real.ofDigits (x i) ∈ C N
  have he : E N = s := hN
  simpa [C,he,hs] using subset_closure his

noncomputable def pick (d s : Finset ℕ) : ℕ := if h : (d \ s).Nonempty then (d \ s).min' h else 0

noncomputable def used (d : ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => insert (pick (d n) (used d n)) (used d n)

lemma used_card (d : ℕ → Finset ℕ) (n : ℕ) : (used d n).card ≤ n := by
  induction n with
  | zero => simp [used]
  | succ n ih => exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ih)

lemma pick_mem {d : ℕ → Finset ℕ} {n : ℕ} (hc : n < (d n).card) :
    pick (d n) (used d n) ∈ d n \ used d n := by
  have H : (d n \ used d n).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro h
    have := Finset.card_le_card h
    have := used_card d n
    omega
  simpa [pick, H] using (d n \ used d n).min'_mem H

lemma selection_injective (d : ℕ → Finset ℕ) (hd : ∀ n, n < (d n).card) :
    Function.Injective (fun n => pick (d n) (used d n)) := by
  have hm : Monotone (used d) := monotone_nat_of_le_succ (fun n _ hx => by rw [used]; exact Finset.mem_insert_of_mem hx)
  have hne : ∀ {i j : ℕ}, i < j → pick (d i) (used d i) ≠ pick (d j) (used d j) := by
    intro i j hij he
    have hmem : pick (d i) (used d i) ∈ used d (i+1) := by simp [used]
    have ht := hm (show i+1 ≤ j by omega) hmem
    exact (Finset.mem_sdiff.mp (pick_mem (hd j))).2 (he ▸ ht)
  intro i j he
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hne hij he).elim
  · rfl
  · exact (hne hji he.symm).elim

lemma cofinal_sel {W : Set ℕ} (hW : ∀ N : ℕ, ∃ n ≥ N, n ∈ W) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, s n ∈ W := by
  choose t ht htW using hW
  let s : ℕ → ℕ := Nat.rec (t 0) (fun _ a => t (a+1))
  exact ⟨s, strictMono_nat_of_lt_succ (fun n => ht (s n+1)), fun n => by cases n <;> apply htW⟩

abbrev Code (A : Type) := Finset (ℕ × A)

noncomputable def codeDecode (A : Type) [Encodable A] (n : ℕ) : Code A :=
  (Encodable.decode (α := Code A) n).getD ∅

noncomputable def chosenDom {A : Type} (c : ℕ → Code A) (n : ℕ) : Finset ℕ := by
  classical
  exact if n < ((c n).image Prod.fst).card then (c n).image Prod.fst else Finset.range (n+1)

lemma chosenDom_card {A : Type} (c : ℕ → Code A) (n : ℕ) : n < (chosenDom c n).card := by
  classical
  by_cases h : n < ((c n).image Prod.fst).card <;> simp [chosenDom,h]

noncomputable def readAt {A : Type} [Inhabited A] (s : Code A) (k : ℕ) : A := by
  classical
  exact if h : ∃ a, (k,a) ∈ s then Classical.choose h else default

noncomputable def unpack {A : Type} [Inhabited A] (c : ℕ → Code A) (k : ℕ) : A := by
  classical
  let u := fun n => pick (chosenDom c n) (used (chosenDom c) n)
  exact if h : ∃ n, u n = k then readAt (c (Classical.choose h)) k else default

lemma unpack_at {A : Type} [Inhabited A] (c : ℕ → Code A) (n : ℕ) :
    unpack c (pick (chosenDom c n) (used (chosenDom c) n)) =
      readAt (c n) (pick (chosenDom c n) (used (chosenDom c) n)) := by
  classical
  dsimp [unpack]
  split
  · rename_i h
    rw [selection_injective _ (chosenDom_card c) (Classical.choose_spec h)]
  · rename_i h
    exact (h ⟨n,rfl⟩).elim

lemma cofinal_partial {ι A : Type} [Encodable A] [Inhabited A] (f : ι → ℕ → ℕ)
    (hf : ∀ v : ℕ → ℕ, ∃ i, ∀ N : ℕ, ∃ n ≥ N, f i n = v n)
    (w : ℕ → A) {W : Set ℕ} (hW : ∀ N : ℕ, ∃ n ≥ N, n ∈ W) :
    ∃ i, ∀ N : ℕ, ∃ n ≥ N, n ∈ W ∧ unpack (codeDecode A ∘ f i) n = w n := by
  classical
  obtain ⟨s,hs,hsW⟩ := cofinal_sel hW
  let C (n : ℕ) : Code A := (Finset.range (n+1)).image (fun k => (s (n+k), w (s (n+k))))
  have hc (n : ℕ) : n < ((C n).image Prod.fst).card := by
    rw [show ((C n).image Prod.fst) = (Finset.range (n+1)).image (fun k => s (n+k)) by simp [C, Finset.image_image, Function.comp_def]]
    rw [Finset.card_image_of_injective _ (fun x y h => Nat.add_left_cancel (hs.injective h)), Finset.card_range]
    omega
  obtain ⟨i,hi⟩ := hf (fun n => Encodable.encode (C n))
  refine ⟨i, fun N => ?_⟩
  obtain ⟨n,hn,hmatch⟩ := hi N
  let c := codeDecode A ∘ f i
  have hm : c n = C n := by simp [c, codeDecode, hmatch, Encodable.encodek]
  let q := pick (chosenDom c n) (used (chosenDom c) n)
  have hq : q ∈ (C n).image Prod.fst := by
    have hq' := (Finset.mem_sdiff.mp (pick_mem (chosenDom_card c n))).1
    simpa [q,chosenDom,hm,hc n] using hq'
  obtain ⟨⟨k,a⟩, hka, hk⟩ := Finset.mem_image.mp hq
  obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp hka
  have he : s (n+j) = q := (congrArg Prod.fst hv).trans hk
  have hle : ∀ l, l ≤ s l := fun l => hs.id_le l
  refine ⟨q, by have hh := hle (n+j); omega, he ▸ hsW _, ?_⟩
  change unpack c q = w q
  rw [unpack_at c n, hm]
  unfold readAt
  split
  · rename_i h
    obtain ⟨l,hl,hlv⟩ := Finset.mem_image.mp (Classical.choose_spec h)
    have h1 : s (n+l) = q := congrArg Prod.fst hlv
    have h2 : w (s (n+l)) = Classical.choose h := congrArg Prod.snd hlv
    exact h2.symm.trans (congrArg w h1)
  · rename_i h
    apply (h ⟨w q, ?_⟩).elim
    exact Finset.mem_image.mpr ⟨j,hj,by rw [he]⟩

def grow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (grow f n+1) ((Finset.range (grow f n+1)).sup f + 1)

lemma grow_strict (f : ℕ → ℕ) : StrictMono (grow f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (Nat.lt_succ_self _).trans_le (le_max_left ..)

lemma grow_step (f : ℕ → ℕ) {n m : ℕ} (hm : m ≤ grow f n) : f m < grow f (n+1) := by
  have h := Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  exact (Nat.lt_succ_of_le h).trans_le (le_max_right ..)

lemma partition (f : ℕ → ℕ) (k : ℕ) : ∃ n, grow f n ≤ k ∧ k < grow f (n+1) := by
  have hex : ∃ n, k < grow f n := ⟨k+1, (Nat.lt_succ_self _).trans_le ((grow_strict f).id_le _)⟩
  let n := Nat.find hex
  have hn : k < grow f n := Nat.find_spec hex
  cases he : n with
  | zero => rw [he] at hn; simp [grow] at hn
  | succ m =>
    exact ⟨m, le_of_not_gt (Nat.find_min hex (show m < n by omega)), he ▸ hn⟩

lemma partition_unique (f : ℕ → ℕ) {k n m : ℕ}
    (hn : grow f n ≤ k ∧ k < grow f (n+1)) (hm : grow f m ≤ k ∧ k < grow f (m+1)) : n = m := by
  have hle : ∀ a b : ℕ, grow f a ≤ k → k < grow f (b+1) → a ≤ b := by
    intro a b ha hb
    by_contra! hl
    have h := (grow_strict f).monotone (show b+1 ≤ a by omega)
    omega
  exact le_antisymm (hle n m hn.1 hm.2) (hle m n hm.1 hn.2)

def wordBit (w : Word) (k : ℕ) : Fin 2 := if h : k < w.1 then w.2 ⟨k,h⟩ else 0

noncomputable def paste (f : ℕ → ℕ) (w : ℕ → Word) (k : ℕ) : Fin 2 :=
  let j := Classical.choose (partition f k)
  wordBit (w (grow f j)) (k-grow f j)

lemma paste_agree (f : ℕ → ℕ) (w : ℕ → Word) (n : ℕ)
    (hn : grow f n + (w (grow f n)).1 ≤ grow f (n+1)) (i : Fin (w (grow f n)).1) :
    paste f w (grow f n + i) = (w (grow f n)).2 i := by
  have hi : (i:ℕ) < (w (grow f n)).1 := i.isLt
  let m := Classical.choose (partition f (grow f n + ↑i))
  have he : m = n := partition_unique f (Classical.choose_spec (partition f (grow f n + ↑i)))
    (show grow f n ≤ grow f n + i ∧ grow f n + i < grow f (n+1) by omega)
  change wordBit (w (grow f m)) (grow f n + ↑i - grow f m) = _
  rw [he]
  simp [wordBit,hi]

lemma grow_good {ι : Type} (f : ι → ℕ → ℕ)
    (hf : ∀ v : ℕ → ℕ, ∃ i, ∀ N : ℕ, ∃ n ≥ N, f i n = v n)
    (w : ℕ → Word) : ∃ i, ∀ N : ℕ, ∃ k ≥ N, ∃ j,
        k = grow (f i) j ∧ k + (w k).1 ≤ grow (f i) (j+1) := by
  let H (q : ℕ) := (Finset.range (q+1)).sup (fun j => j + (w j).1)
  have hH : Monotone H := by
    intro a b hab
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab))
  have hbound (j : ℕ) : j + (w j).1 ≤ H j := Finset.le_sup (f := fun t => t + (w t).1)
    (Finset.mem_range.mpr (Nat.lt_succ_self j))
  obtain ⟨i,hi⟩ := hf (fun q => H (H q))
  refine ⟨i, fun N => ?_⟩
  obtain ⟨q,hq,hq'⟩ := hi (grow (f i) N)
  obtain ⟨j,hj,hj'⟩ := partition (f i) q
  have hjN : N ≤ j := by
    by_contra! hn
    have hh := (grow_strict (f i)).monotone (show j+1 ≤ N by omega)
    omega
  by_cases hg : H (grow (f i) j) ≤ grow (f i) (j+1)
  · exact ⟨_, hjN.trans ((grow_strict (f i)).id_le j), j, rfl, (hbound _).trans hg⟩
  · have hh := hH hj
    have hg' : grow (f i) (j+1) ≤ H q := by omega
    have hh' := hH hg'
    have hstep := grow_step (f i) (n := j+1) hj'.le
    have hl : H (grow (f i) (j+1)) ≤ grow (f i) (j+1+1) := by omega
    exact ⟨_, (show N ≤ j+1 by omega).trans ((grow_strict (f i)).id_le (j+1)), j+1, rfl, (hbound _).trans hl⟩

lemma ed_small {ι : Type} (f : ι → ℕ → ℕ)
    (avoid : ∀ x : (ι × ι) → ℕ → Fin 2,
      ∃ w : ℕ → Word, ∀ i, ∃ N : ℕ, ∀ n ≥ N, ¬ ∀ k : Fin (w n).1, x i (n+k) = (w n).2 k) :
    ∃ g : ℕ → ℕ, ∀ i, ∃ N : ℕ, ∀ n ≥ N, f i n ≠ g n := by
  classical
  let enc : Encodable Word := Encodable.ofCountable _
  let inh : Inhabited Word := ⟨⟨0, fun _ => 0⟩⟩
  by_contra! hf
  let decode (i : ι) := unpack (codeDecode Word ∘ f i)
  let x (ij : ι × ι) := paste (f ij.1) (decode ij.2)
  obtain ⟨w,hw⟩ := avoid x
  obtain ⟨i,hi⟩ := grow_good f hf w
  let W : Set ℕ := {k | ∃ j, k = grow (f i) j ∧ k + (w k).1 ≤ grow (f i) (j+1)}
  obtain ⟨j,hj⟩ := cofinal_partial f hf w (W := W) hi
  obtain ⟨N,hN⟩ := hw (i,j)
  obtain ⟨k,hk,⟨m,rfl,hm⟩,he⟩ := hj N
  change decode j (grow (f i) m) = w (grow (f i) m) at he
  apply hN _ hk
  change ∀ l : Fin (w (grow (f i) m)).1,
    paste (f i) (decode j) (grow (f i) m + l) = (w (grow (f i) m)).2 l
  rw [← he]
  exact paste_agree _ _ _ (by rwa [he])

lemma slope_close {x y a b : ℝ} (hy : 0 < y) (hxy : 2*y ≤ x)
    (hx : |a*x+b-x^2| < x^2/10) (hy' : |a*y+b-y^2| < y^2/10) :
    x+y-x/3 < a ∧ a < x+y+x/3 := by
  have hx0 : 0 < x := by linarith
  have hs : y^2 ≤ x^2/4 := by nlinarith [mul_nonneg (show 0 ≤ x-2*y by linarith) (show 0 ≤ x+2*y by linarith)]
  have hbound : (x^2+y^2)/10 < (x-y)*(x/3) := by
    nlinarith [mul_nonneg (show 0 ≤ x-2*y by linarith) hx0.le, sq_pos_of_pos hx0]
  have hlo : -(x-y)*(x/3) < (x-y)*(a-(x+y)) := by
    rw [abs_lt] at hx hy'
    nlinarith only [hx.1, hy'.2, hbound]
  have hhi : (x-y)*(a-(x+y)) < (x-y)*(x/3) := by
    rw [abs_lt] at hx hy'
    nlinarith only [hx.2, hy'.1, hbound]
  have hp : 0 < x-y := by linarith
  have hl := lt_of_mul_lt_mul_left (show (x-y)*(-x/3) < (x-y)*(a-(x+y)) by linarith) hp.le
  have hh := lt_of_mul_lt_mul_left hhi hp.le
  constructor <;> linarith

lemma no_three {x y z a b : ℝ} (hz : 0 < z) (hxy : 2*y ≤ x) (hyz : 2*z ≤ y)
    (hx : |a*x+b-x^2| < x^2/10) (hy : |a*y+b-y^2| < y^2/10)
    (hz' : |a*z+b-z^2| < z^2/10) : False := by
  have H := slope_close (show 0 < y by linarith) hxy hx hy
  have K := slope_close hz hyz hy hz'
  linarith [H.1, K.2]

lemma open_choices {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ V : ℕ → Set (ℝ × ℝ), (∀ k, IsOpen (V k) ∧ (V k).Nonempty ∧ V k ⊆ U) ∧
    ∀ (p v : ℝ × ℝ) ⦃i j k : ℕ⦄, i < j → j < k →
      (∀ m ∈ ({i,j,k} : Set ℕ), ∃ t : ℝ, p + t • v ∈ V m) → False := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp ho q hq
  let r := min (ε/2) (1/2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hre : r < ε := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hr1 : r ≤ 1/2 := min_le_right ..
  let d (n : ℕ) := r / (4 : ℝ)^(n+1)
  have dp n : 0 < d n := by dsimp [d]; positivity
  have d4 : ∀ {i j : ℕ}, i < j → 4*d j ≤ d i := by
    intro i j hij
    have hpow : (4 : ℝ)^(i+2) ≤ 4^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hh := div_le_div_of_nonneg_left hr.le (by positivity : (0:ℝ)<4^(i+2)) hpow
    change 4*(r/4^(j+1)) ≤ r/4^(i+1)
    calc
      4*(r/4^(j+1)) ≤ 4*(r/4^(i+2)) := by linarith
      _ = r/4^(i+1) := by rw [show i+2=i+1+1 by omega, pow_succ]; ring
  have dr (n : ℕ) : 2*d n ≤ r := by
    have hp : (4:ℝ) ≤ 4^(n+1) := le_self_pow₀ (by norm_num) (by omega)
    have hh := div_le_div_of_nonneg_left hr.le (by norm_num : (0:ℝ)<4) hp
    change 2*(r/4^(n+1)) ≤ r
    linarith
  let V (n : ℕ) : Set (ℝ × ℝ) := {z | d n < z.1-q.1 ∧ z.1-q.1 < 2*d n ∧
    |(z.2-q.2)-(z.1-q.1)^2| < (z.1-q.1)^2/10}
  refine ⟨V, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · have h₁ : Continuous (fun z : ℝ × ℝ => z.1-q.1) := by fun_prop
      have h₂ : Continuous (fun z : ℝ × ℝ => |(z.2-q.2)-(z.1-q.1)^2|) := by fun_prop
      have h₃ : Continuous (fun z : ℝ × ℝ => (z.1-q.1)^2/10) := by fun_prop
      exact (isOpen_lt continuous_const h₁).inter <|
        (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ h₃)
    · refine ⟨(q.1+3*d n/2, q.2+(3*d n/2)^2), ?_⟩
      change d n < q.1+3*d n/2-q.1 ∧ q.1+3*d n/2-q.1 < 2*d n ∧ _
      have h₁ : q.1+3*d n/2-q.1 = 3*d n/2 := by ring
      have h₂ : q.2+(3*d n/2)^2-q.2 = (3*d n/2)^2 := by ring
      rw [h₁]
      refine ⟨by linarith [dp n], by linarith [dp n], ?_⟩
      change |(q.2+(3*d n/2)^2-q.2)-(3*d n/2)^2| < (3*d n/2)^2/10
      rw [h₂,sub_self,abs_zero]
      have := dp n
      positivity
    · intro z hz
      apply hb
      obtain ⟨hz1,hz2,hz3⟩ := hz
      have hx : 0 < z.1-q.1 := (dp n).trans hz1
      have hx' : z.1-q.1 < r := hz2.trans_le (dr n)
      have hsq : (z.1-q.1)^2 ≤ (z.1-q.1)/2 := by
        nlinarith [mul_nonneg hx.le (show 0 ≤ 1/2-(z.1-q.1) by linarith)]
      rw [abs_lt] at hz3
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      constructor <;> constructor <;> linarith [hz3.1,hz3.2]
  · intro p v i j k hij hjk h
    obtain ⟨s,hs⟩ := h i (by simp)
    obtain ⟨t,ht⟩ := h j (by simp)
    obtain ⟨u,hu⟩ := h k (by simp)
    let x := p.1+s*v.1-q.1
    let y := p.1+t*v.1-q.1
    let z := p.1+u*v.1-q.1
    change d i < x ∧ x < 2*d i ∧ |(p.2+s*v.2-q.2)-x^2| < x^2/10 at hs
    change d j < y ∧ y < 2*d j ∧ |(p.2+t*v.2-q.2)-y^2| < y^2/10 at ht
    change d k < z ∧ z < 2*d k ∧ |(p.2+u*v.2-q.2)-z^2| < z^2/10 at hu
    have hxy : 2*y ≤ x := by linarith [d4 hij, hs.1, ht.2.1]
    have hyz : 2*z ≤ y := by linarith [d4 hjk, ht.1, hu.2.1]
    have hz : 0 < z := (dp k).trans hu.1
    by_cases hv : v.1 = 0
    · have he : x = y := by simp [x,y,hv]
      linarith
    · let a := v.2/v.1
      let b := p.2-q.2-a*(p.1-q.1)
      have he (t : ℝ) : a*(p.1+t*v.1-q.1)+b = p.2+t*v.2-q.2 := by
        dsimp [a,b]
        field_simp
        ring
      apply no_three hz hxy hyz (a := a) (b := b)
      · change |a*(p.1+s*v.1-q.1)+b-x^2| < _
        rw [he]; exact hs.2.2
      · change |a*(p.1+t*v.1-q.1)+b-y^2| < _
        rw [he]; exact ht.2.2
      · change |a*(p.1+u*v.1-q.1)+b-z^2| < _
        rw [he]; exact hu.2.2

lemma basis_seq (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X] :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ (U n).Nonempty) ∧
      ∀ (V : Set X), IsOpen V → V.Nonempty → ∀ N : ℕ, ∃ n ≥ N, U n ⊆ V := by
  classical
  let B := countableBasis X
  have hBc : B.Countable := countable_countableBasis X
  have hB : IsTopologicalBasis B := isBasis_countableBasis X
  let b := B.enumerateCountable hBc ∅
  let U (n : ℕ) := if b n.unpair.1 ∈ B ∧ (b n.unpair.1).Nonempty then b n.unpair.1 else Set.univ
  refine ⟨U, ?_, ?_⟩
  · intro n
    by_cases hn : b n.unpair.1 ∈ B ∧ (b n.unpair.1).Nonempty
    · have hh : IsOpen (b n.unpair.1) ∧ (b n.unpair.1).Nonempty := ⟨hB.isOpen hn.1, hn.2⟩
      simpa only [U, if_pos hn] using hh
    · simp [U, hn]
  · intro V hVo hV N
    obtain ⟨x,hx⟩ := hV
    obtain ⟨W,hW,hxW,hWV⟩ := hB.exists_subset_of_mem_open hx hVo
    obtain ⟨i, hi⟩ := B.subset_range_enumerate hBc ∅ hW
    refine ⟨Nat.pair i N, Nat.right_le_pair _ _, ?_⟩
    simpa [U, Nat.unpair_pair, show b i = W from hi, hW, show W.Nonempty from ⟨x,hxW⟩] using hWV

lemma cover_two (P : ℕ → Prop)
    (H : ∀ i j k : ℕ, i < j → j < k → P i → P j → P k → False) :
    ∃ a b : ℕ, ∀ k, P k → k = a ∨ k = b := by
  classical
  by_cases hp : ∃ a, P a
  · obtain ⟨a,ha⟩ := hp
    by_cases hq : ∃ b, P b ∧ b ≠ a
    · obtain ⟨b,hb,hba⟩ := hq
      refine ⟨a,b, fun k hk => ?_⟩
      by_contra! h
      obtain hab | hba' := lt_or_gt_of_ne hba.symm
      · obtain hka | hak := lt_or_gt_of_ne h.1
        · exact H _ _ _ hka hab hk ha hb
        · obtain hkb | hbk := lt_or_gt_of_ne h.2
          · exact H _ _ _ hak hkb ha hk hb
          · exact H _ _ _ hab hbk ha hb hk
      · obtain hkb | hbk := lt_or_gt_of_ne h.2
        · exact H _ _ _ hkb hba' hk hb ha
        · obtain hka | hak := lt_or_gt_of_ne h.1
          · exact H _ _ _ hbk hka hb hk ha
          · exact H _ _ _ hba' hak hb ha hk
    · exact ⟨a,a,fun k hk => Or.inl (by by_contra hh; exact hq ⟨k,hk,hh⟩)⟩
  · exact ⟨0,0,fun k hk => (hp ⟨k,hk⟩).elim⟩

lemma bool_bound {ι : Type} (hi : Cardinal.mk ι ≤ Cardinal.aleph 1) :
    Cardinal.mk (ι × Bool) ≤ Cardinal.aleph 1 := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  apply Cardinal.mul_le_of_le (Cardinal.aleph0_le_aleph _) hi
  have hh : Cardinal.mk Bool ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  exact hh.trans (Cardinal.aleph0_le_aleph _)

lemma sq_bound {ι : Type} (hi : Cardinal.mk ι ≤ Cardinal.aleph 1) :
    Cardinal.mk (ι × ι) ≤ Cardinal.aleph 1 := by
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_le_of_le (Cardinal.aleph0_le_aleph _) hi hi

lemma geometric_main (L : Set (Set (ℝ × ℝ)))
    (hline : ∀ l ∈ L, ∃ p v : ℝ × ℝ, v ≠ 0 ∧ l = range (fun t : ℝ => p + t • v))
    (hed : ∀ (f : (↥L × Bool) → ℕ → ℕ), ∃ g : ℕ → ℕ, ∀ i, ∃ N : ℕ, ∀ n ≥ N, f i n ≠ g n) :
    IsMeagre (⋃₀ L) := by
  classical
  obtain ⟨U,hU,hbase⟩ := basis_seq (ℝ × ℝ)
  choose V hV hVT using fun n => open_choices (hU n).1 (hU n).2
  have Hbad (l : ↥L) (n : ℕ) : ∃ a b : ℕ, ∀ k, (l.val ∩ V n k).Nonempty → k = a ∨ k = b := by
    obtain ⟨p,v,_,he⟩ := hline l l.property
    apply cover_two
    intro i j k hij hjk hi hj hk
    apply hVT n p v hij hjk
    intro m hm
    rw [mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl <;>
      first | (obtain ⟨x,hx,hx'⟩ := hi; rw [he] at hx; obtain ⟨t,rfl⟩ := hx; exact ⟨t,hx'⟩)
            | (obtain ⟨x,hx,hx'⟩ := hj; rw [he] at hx; obtain ⟨t,rfl⟩ := hx; exact ⟨t,hx'⟩)
            | (obtain ⟨x,hx,hx'⟩ := hk; rw [he] at hx; obtain ⟨t,rfl⟩ := hx; exact ⟨t,hx'⟩)
  choose a b hab using Hbad
  let f (l : ↥L × Bool) (n : ℕ) := if l.2 then a l.1 n else b l.1 n
  obtain ⟨g,hg⟩ := hed f
  let D (N : ℕ) := ⋃ n, ⋃ (_ : N ≤ n), V n (g n)
  have hD (N : ℕ) : IsOpen (D N) ∧ Dense (D N) := by
    refine ⟨isOpen_iUnion (fun n => isOpen_iUnion (fun _ => (hV n (g n)).1)), ?_⟩
    rw [dense_iff_inter_open]
    intro W hWo hWne
    obtain ⟨n,hn,hnW⟩ := hbase W hWo hWne N
    obtain ⟨x,hx⟩ := (hV n (g n)).2.1
    exact ⟨x, hnW ((hV n (g n)).2.2 hx), mem_iUnion₂.mpr ⟨n,hn,hx⟩⟩
  have hm (N : ℕ) : IsMeagre (D N)ᶜ := by
    have hh : IsClosed (D N)ᶜ ∧ IsNowhereDense (D N)ᶜ :=
      isClosed_isNowhereDense_iff_compl.mpr (by simpa only [compl_compl] using hD N)
    exact hh.2.isMeagre
  apply (isMeagre_iUnion hm).mono
  intro x hx
  obtain ⟨l,hl,hxl⟩ := mem_sUnion.mp hx
  let l' : ↥L := ⟨l,hl⟩
  obtain ⟨Na,hNa⟩ := hg (l',true)
  obtain ⟨Nb,hNb⟩ := hg (l',false)
  refine mem_iUnion.mpr ⟨max Na Nb, ?_⟩
  intro hxD
  obtain ⟨n,hn,hxn⟩ := mem_iUnion₂.mp hxD
  have ha : a l' n ≠ g n := by simpa [f] using hNa n ((le_max_left ..).trans hn)
  have hb : b l' n ≠ g n := by simpa [f] using hNb n ((le_max_right ..).trans hn)
  exact (hab l' n (g n) ⟨x,hxl,hxn⟩).elim (fun h => ha h.symm) (fun h => hb h.symm)

end OMA.Mo225412

theorem OMA.solution : type_of% @OMA.S_mo_225412.main := by
  intro h L hL hline
  have hl : Cardinal.mk ↥L = Cardinal.aleph 1 := hL
  have hf : ∀ l ∈ L, ∃ p v : ℝ × ℝ, v ≠ 0 ∧ l = range (fun t : ℝ => p + t • v) := by
    intro l hl
    obtain ⟨p,v,hv,he⟩ := hline l hl
    refine ⟨p,v,hv,?_⟩
    rw [he]
    ext x
    simp only [mem_setOf_eq, mem_range]
    exact exists_congr fun _ => eq_comm
  apply OMA.Mo225412.geometric_main L hf
  intro f
  apply OMA.Mo225412.ed_small f
  intro x
  exact OMA.Mo225412.avoid_words x
    (OMA.Mo225412.real_range_small h (OMA.Mo225412.sq_bound (OMA.Mo225412.bool_bound hl.le)) _)
