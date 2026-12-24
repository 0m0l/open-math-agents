import OMAReductions.R_Erdos273_erdos_273_R1_H2_R2_H1_R1
import Mathlib

/-
Berge's bicolouring theorem as stated in Schrijver, Combinatorial
Optimization, (83.7), using the deletion argument in (83.4) cited by
@Ethant35. https://www.lamsade.dauphine.fr/~cornaz/Enseignement/M2_MODO/DATA/C8.PDF

Use the graph whose edges are the two-element traces on the current
vertex set. We obtain a deletable vertex by growing a connected set
one vertex at a time. The last vertex has all its neighbours in the
previous connected set. Any two of those neighbours are linked there
by a path. Closing it through the deleted vertex gives a submatrix
with two ones in every row and column, so the path has even length.
-/

open Finset
namespace BergeColouring

private abbrev Family := Finset (Finset ℕ)

private def Balanced (F : Family) : Prop :=
  ∀ G ⊆ F, ∀ U : Finset ℕ, G.card = U.card →
    (∀ e ∈ G, (e ∩ U).card = 2) →
    (∀ d ∈ U, (G.filter fun e => d ∈ e).card = 2) → Even U.card

private def Adj (F : Family) (W : Finset ℕ) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ e ∈ F, e ∩ W = {x, y}

private def Good (F : Family) (W : Finset ℕ) (f : ℕ → Bool) : Prop :=
  ∀ e ∈ F, ∀ x ∈ e ∩ W, ∀ y ∈ e ∩ W, x ≠ y →
    ∀ t : Bool, ∃ z ∈ e ∩ W, f z = t

variable {F G : Family} {W U S e : Finset ℕ} {a b c : ℕ}

private lemma Adj.symm (h : Adj F W a b) : Adj F W b a := by
  obtain ⟨hn, e, he, htr⟩ := h
  exact ⟨hn.symm, e, he, htr.trans (pair_comm _ _)⟩

private lemma Adj.right (h : Adj F W a b) : b ∈ W := by
  obtain ⟨_, e, _, htr⟩ := h
  have : b ∈ e ∩ W := by simp [htr]
  exact (mem_inter.mp this).2

private lemma trace_restrict (h : e ∩ W = {a, b}) (hw : U ⊆ W)
    (ha : a ∈ U) (hb : b ∈ U) : e ∩ U = {a, b} := by
  ext x
  simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨he, hx⟩
    have : x ∈ e ∩ W := mem_inter.mpr ⟨he, hw hx⟩
    simpa [h] using this
  · intro hx
    have : x ∈ e ∩ W := by simpa [h] using hx
    exact ⟨(mem_inter.mp this).1, by rcases hx with rfl|rfl <;> assumption⟩

private lemma Good.opposite {f : ℕ → Bool} (hg : Good F U f) (hw : U ⊆ W)
    (ha : a ∈ U) (hb : b ∈ U) (hab : Adj F W a b) : f a ≠ f b := by
  obtain ⟨hn, e, he, htr⟩ := hab
  have tr := trace_restrict htr hw ha hb
  obtain ⟨z, hz, hz'⟩ := hg e he a (by simp [tr]) b (by simp [tr]) hn (!f a)
  simp only [tr, mem_insert, mem_singleton] at hz
  intro h
  have hza : f z = f a := by rcases hz with rfl|rfl <;> simp_all
  rw [hza] at hz'
  cases hfa : f a <;> simp [hfa] at hz'

-- The two endpoint contributions coincide for a path of length zero.
private structure Chain (F : Family) (W : Finset ℕ) (G : Family) (U : Finset ℕ)
    (a b : ℕ) : Prop where
  rows : G ⊆ F
  cols : U ⊆ W
  left : a ∈ U
  right : b ∈ U
  count : G.card + 1 = U.card
  two : ∀ e ∈ G, (e ∩ W).card = 2 ∧ e ∩ W ⊆ U
  deg : ∀ d ∈ U, (G.filter fun e => d ∈ e).card + (if d = a then 1 else 0) +
    (if d = b then 1 else 0) = 2
  parity : ∀ f : ℕ → Bool,
    (∀ x ∈ U, ∀ y ∈ U, Adj F W x y → f x ≠ f y) → (Even U.card ↔ f a ≠ f b)

private lemma Chain.single (F : Family) (ha : a ∈ W) : Chain F W ∅ {a} a a := by
  refine ⟨by simp, by simpa using ha, by simp, by simp, by simp, by simp, ?_, ?_⟩
  · simp
  · simp

private lemma Chain.symm (h : Chain F W G U a b) : Chain F W G U b a := by
  refine ⟨h.rows, h.cols, h.right, h.left, h.count, h.two, ?_, ?_⟩
  · intro d hd
    rw [add_right_comm]; exact h.deg d hd
  · intro f hf
    exact (h.parity f hf).trans ne_comm

private lemma Chain.fresh (h : Chain F W G U a b) (hc : c ∈ W) (hcu : c ∉ U)
    (hce : c ∈ e) : e ∉ G := fun he => hcu ((h.two e he).2 (mem_inter.mpr ⟨hce, hc⟩))

private lemma deg_insert (hne : e ∉ G) (d : ℕ) :
    ((insert e G).filter fun r => d ∈ r).card =
      (G.filter fun r => d ∈ r).card + (if d ∈ e then 1 else 0) := by
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun he => hne (mem_filter.mp he).1)]
  · simp

private lemma Chain.extend (h : Chain F W G U a b) (hc : c ∈ W) (hcu : c ∉ U)
    (he : e ∈ F) (htr : e ∩ W = {c, a}) : Chain F W (insert e G) (insert c U) c b := by
  have hca : c ≠ a := fun hh => hcu (hh.symm ▸ h.left)
  have hcb : c ≠ b := fun hh => hcu (hh.symm ▸ h.right)
  have hce : c ∈ e := (mem_inter.mp (show c ∈ e ∩ W by simp [htr])).1
  have hne := h.fresh hc hcu hce
  have su : U ⊆ insert c U := subset_insert _ _
  refine ⟨insert_subset he h.rows, insert_subset hc h.cols, mem_insert_self _ _, su h.right,
    ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hne, card_insert_of_notMem hcu, h.count]
  · intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · rw [htr]
      exact ⟨card_pair hca, by simp [h.left]⟩
    · exact ⟨(h.two _ hr).1, (h.two _ hr).2.trans su⟩
  · intro d hd
    rw [deg_insert hne]
    rcases mem_insert.mp hd with rfl|hd
    · have hzero : (G.filter fun r => d ∈ r) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro r hr
        exact h.fresh hc hcu (mem_filter.mp hr).2 (mem_filter.mp hr).1
      simp [hzero, hce, hcb]
    · have hdc : d ≠ c := fun eq => hcu (eq ▸ hd)
      have heq : d ∈ e ↔ d = a := by
        have : d ∈ e ∩ W ↔ d = a := by simp [htr, hdc]
        simpa [h.cols hd] using this
      simp only [heq, if_neg hdc, add_zero]
      exact h.deg d hd
  · intro f hf
    have hpar := h.parity f (fun x hx y hy => hf x (su hx) y (su hy))
    have hn := hf c (mem_insert_self _ _) a (su h.left) ⟨hca, e, he, htr⟩
    rw [card_insert_of_notMem hcu, Nat.even_add_one, hpar, not_not, Bool.eq_not_of_ne hn]
    cases f a <;> cases f b <;> decide

-- One more row closes a nontrivial path. The row is assumed unused.
private lemma Chain.close (h : Chain F W G U a b) (hbal : Balanced F)
    (he : e ∈ F) (hne : e ∉ G) (htr : e ∩ W = {a, b}) (hab : a ≠ b) : Even U.card := by
  apply hbal (insert e G) (insert_subset he h.rows) U
  · rw [card_insert_of_notMem hne, h.count]
  · intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · rw [trace_restrict htr h.cols h.left h.right, card_pair hab]
    · obtain ⟨hc, hs⟩ := h.two r hr
      have eq : r ∩ U = r ∩ W := by
        exact Subset.antisymm (inter_subset_inter_left h.cols)
          (fun d hd => mem_inter.mpr ⟨(mem_inter.mp hd).1, hs hd⟩)
      exact eq ▸ hc
  · intro d hd
    rw [deg_insert hne]
    have hm : d ∈ e ↔ d = a ∨ d = b := by
      have : d ∈ e ∩ W ↔ d = a ∨ d = b := by simp [htr]
      simpa [h.cols hd] using this
    have hdeg := h.deg d hd
    by_cases ha : d = a
    · subst d; simpa [hm, hab] using hdeg
    · simp only [hm, ha, false_or, if_false, add_zero] at hdeg ⊢
      exact hdeg

private lemma Chain.same_colour (h : Chain F W G U a b) (hbal : Balanced F)
    (hc : c ∈ W) (hcu : c ∉ U) (hca : Adj F W c a) (hcb : Adj F W c b)
    {f : ℕ → Bool} (hopp : ∀ x ∈ U, ∀ y ∈ U, Adj F W x y → f x ≠ f y) : f a = f b := by
  by_cases hab : a = b
  · exact congrArg f hab
  obtain ⟨_, e, he, htr⟩ := hca
  obtain ⟨hn, r, hr, htr'⟩ := hcb
  have hre : r ≠ e := by
    intro heq
    subst r
    have : b ∈ e ∩ W := by simp [htr']
    simp [htr, hn.symm, Ne.symm hab] at this
  have hcr : c ∈ r := (mem_inter.mp (show c ∈ r ∩ W by simp [htr'])).1
  have hnew : r ∉ insert e G := by simp [hre, h.fresh hc hcu hcr]
  have even := (h.extend hc hcu he htr).close hbal hr hnew htr' hn
  rw [card_insert_of_notMem hcu, Nat.even_add_one, h.parity f hopp, not_not] at even
  exact even

-- Only require chains whose columns stay within the set. Row traces
-- are always taken on the full current ground set W.
private def Linked (F : Family) (W S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ G U, Chain F W G U x y ∧ U ⊆ S

private lemma Linked.grow (hl : Linked F W S) (ha : a ∈ S) (hadj : Adj F W a b)
    (hb : b ∉ S) : Linked F W (insert b S) := by
  have hbw := hadj.right
  have hs : S ⊆ insert b S := subset_insert _ _
  obtain ⟨_, e, he, htr⟩ := hadj.symm
  have step : ∀ y ∈ S, ∃ G U, Chain F W G U b y ∧ U ⊆ insert b S := by
    intro y hy
    obtain ⟨G, U, h, hu⟩ := hl a ha y hy
    exact ⟨_, _, h.extend hbw (fun hu' => hb (hu hu')) he htr,
      insert_subset (mem_insert_self _ _) (hu.trans hs)⟩
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|hxS
  · rcases mem_insert.mp hy with hxy|hy
    · subst y
      exact ⟨_, _, Chain.single F hbw, by simp⟩
    · exact step y hy
  · rcases mem_insert.mp hy with rfl|hy
    · obtain ⟨G, U, h, hu⟩ := step x hxS
      exact ⟨G, U, h.symm, hu⟩
    · obtain ⟨G, U, h, hu⟩ := hl x hxS y hy
      exact ⟨G, U, h, hu.trans hs⟩

-- Take a largest set built by successive attachments. The last
-- attachment is a vertex whose neighbours remain linked upon deletion.
private lemma deletable (F : Family) (hw : W.Nonempty) :
    ∃ c ∈ W, ∃ S ⊆ W.erase c, Linked F W S ∧ ∀ b, Adj F W c b → b ∈ S := by
  classical
  let candidates := W.powerset.filter fun T =>
    Linked F W T ∧ ∃ c ∈ T, Linked F W (T.erase c)
  have hn : candidates.Nonempty := by
    obtain ⟨c, hc⟩ := hw
    refine ⟨{c}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hc), ?_, c,
      by simp, ?_⟩⟩
    · intro x hx y hy
      rw [mem_singleton] at hx hy
      subst x y
      exact ⟨_, _, Chain.single F hc, Subset.rfl⟩
    · simp [Linked]
  obtain ⟨T, ht, hmax⟩ := exists_max_image candidates card hn
  obtain ⟨htw, hl, c, hc, he⟩ := mem_filter.mp ht
  have htw' := mem_powerset.mp htw
  refine ⟨c, htw' hc, T.erase c, erase_subset_erase c htw', he, ?_⟩
  intro b hadj
  refine mem_erase.mpr ⟨hadj.1.symm, ?_⟩
  by_contra hb
  have hbig : insert b T ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hadj.right htw'),
      hl.grow hc hadj hb, b, mem_insert_self _ _, ?_⟩
    simpa [hb] using hl
  have hh := hmax _ hbig
  rw [card_insert_of_notMem hb] at hh
  omega

private lemma extension_colour (hbal : Balanced F) (hc : c ∈ W)
    (hs : S ⊆ W.erase c) (hl : Linked F W S) (hn : ∀ b, Adj F W c b → b ∈ S)
    {f : ℕ → Bool} (hf : Good F (W.erase c) f) : ∃ t : Bool, ∀ b, Adj F W c b → t ≠ f b := by
  by_cases h : ∃ a, Adj F W c a
  · obtain ⟨a, ha⟩ := h
    refine ⟨!f a, ?_⟩
    intro b hb
    obtain ⟨G, U, path, hu⟩ := hl a (hn a ha) b (hn b hb)
    have hsub := hu.trans hs
    have hcu : c ∉ U := fun h' => (mem_erase.mp (hsub h')).1 rfl
    have eq := path.same_colour hbal hc hcu ha hb (fun _ hx _ hy =>
      hf.opposite (erase_subset _ _) (hsub hx) (hsub hy))
    simp [eq]
  · exact ⟨false, fun b hb => (h ⟨b, hb⟩).elim⟩

private lemma lift_colour {t : Bool} {f : ℕ → Bool} (hf : Good F (W.erase c) f)
    (ht : ∀ b, Adj F W c b → t ≠ f b) : Good F W (fun x => if x = c then t else f x) := by
  intro e he x hx y hy hxy col
  by_cases h : ∃ a ∈ e ∩ W.erase c, ∃ b ∈ e ∩ W.erase c, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    obtain ⟨z, hz, hz'⟩ := hf e he a ha b hb hab col
    obtain ⟨hze, hzw⟩ := mem_inter.mp hz
    obtain ⟨hzc, hzw⟩ := mem_erase.mp hzw
    exact ⟨z, mem_inter.mpr ⟨hze, hzw⟩, by simpa [hzc] using hz'⟩
  have keep : ∀ d ∈ e ∩ W, d ≠ c → d ∈ e ∩ W.erase c := by
    intro d hd hdc
    exact mem_inter.mpr ⟨(mem_inter.mp hd).1, mem_erase.mpr ⟨hdc, (mem_inter.mp hd).2⟩⟩
  have hc : c ∈ e ∩ W := by
    by_contra hc'
    exact h ⟨x, keep x hx (fun hxc => hc' (hxc ▸ hx)), y,
      keep y hy (fun hyc => hc' (hyc ▸ hy)), hxy⟩
  obtain ⟨b, hb, hbc⟩ : ∃ b ∈ e ∩ W, b ≠ c := by
    by_cases hxc : x = c
    · exact ⟨y, hy, by subst x; exact hxy.symm⟩
    · exact ⟨x, hx, hxc⟩
  have tr : e ∩ W = {c, b} := by
    apply Subset.antisymm
    · intro d hd
      by_cases hdc : d = c
      · simp [hdc]
      · have eq : d = b := by
          by_contra hdb
          exact h ⟨d, keep d hd hdc, b, keep b hb hbc, hdb⟩
        simp [eq]
    · exact insert_subset hc (singleton_subset_iff.mpr hb)
  have hn := ht b ⟨hbc.symm, e, he, tr⟩
  by_cases htc : t = col
  · exact ⟨c, hc, by simp [htc]⟩
  · refine ⟨b, hb, ?_⟩
    simp only [if_neg hbc]
    revert hn htc
    cases t <;> cases col <;> cases f b <;> decide

private theorem bicolour (hbal : Balanced F) (W : Finset ℕ) : ∃ f, Good F W f := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hw : W.Nonempty
    · obtain ⟨c, hc, S, hs, hl, hn⟩ := deletable F hw
      obtain ⟨f, hf⟩ := ih _ (erase_ssubset hc)
      obtain ⟨t, ht⟩ := extension_colour hbal hc hs hl hn hf
      exact ⟨_, lift_colour hf ht⟩
    · rw [not_nonempty_iff_eq_empty.mp hw]
      exact ⟨fun _ => false, by simp [Good]⟩

end BergeColouring

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R2_H1_R1.H2 := by
  classical
  intro F hbal V
  let W := (F.biUnion id).filter (· ∈ V)
  obtain ⟨f, hf⟩ := BergeColouring.bicolour (F := F) hbal W
  refine ⟨f, ?_⟩
  intro e he x hx y hy hxy hxV hyV col
  have keep : ∀ a ∈ e, a ∈ V → a ∈ e ∩ W := fun a ha hv =>
    mem_inter.mpr ⟨ha, mem_filter.mpr ⟨mem_biUnion.mpr ⟨e, he, ha⟩, hv⟩⟩
  obtain ⟨z, hz, hz'⟩ := hf e he x (keep x hx hxV) y (keep y hy hyV) hxy col
  exact ⟨z, (mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).2, hz'⟩
