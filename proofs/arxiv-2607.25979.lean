import OMAStatements.S_arxiv_2607_25979
import Mathlib
open Set Order Ordinal Cardinal
open OMA.S_arxiv_2607_25979
private abbrev X := CountableOrdinal
private lemma olim : IsSuccLimit (ω₁ : Ordinal.{0}) := by
  rw [← ord_aleph]
  exact Cardinal.isSuccLimit_ord (by simp)
private def nxt (b : X) : X := ⟨succ b.val, olim.succ_lt b.property⟩
private lemma ltN (b : X) : b < nxt b := by exact lt_succ b.val
private lemma nxtLe {a b : X} (h : a < b) : nxt a ≤ b := by exact succ_le_of_lt (show a.val < b.val from h)
private lemma nxtInj : Function.Injective nxt := by
  intro a b h
  rcases lt_trichotomy a b with h'|h'|h'
  · exact False.elim ((ltN b).not_ge (h ▸ nxtLe h'))
  · exact h'
  · exact False.elim ((ltN a).not_ge (h.symm ▸ nxtLe h'))
private noncomputable def topSeq (s : ℕ → X) : X := ⟨⨆ n, (s n).val, by
  apply Ordinal.iSup_lt_of_lt_cof _ (fun i => (s i).property)
  rw [← ord_aleph, isRegular_aleph_one.cof_ord]
  simp⟩
private lemma leTop (s : ℕ → X) (n : ℕ) : s n ≤ topSeq s := Ordinal.le_iSup _ _
private lemma topLeast (s : ℕ → X) {a : X} (h : ∀ n, s n ≤ a) : topSeq s ≤ a := ciSup_le (fun n => show (s n).val ≤ a.val from h n)
private lemma enumCount (a : X) : Countable (Iio a) := by
  have h : Countable (Iio a.val) := by
    have hc : a.val.card < ℵ₁ := lt_omega_iff_card_lt.mp a.property
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal]
    exact lift_le_aleph0.mpr (Cardinal.lt_aleph_one_iff.mp hc)
  exact Function.Injective.countable
    (f := fun b : Iio a => (⟨b.val.val, b.property⟩ : Iio a.val))
    (by
      intro x y hh
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Iio a.val => z.val) hh)
private lemma tailClub (u : X) : IsClub (Ici u) := by
  constructor
  · intro d hd hn _ a ha
    obtain ⟨b,hb⟩ := hn
    exact le_trans (hd hb) (ha.1 hb)
  · intro a
    exact exists_ge_of_linear u a
private lemma escape (w : X → ℕ → ℕ)
    (hw : ∀ f : ℕ → ℕ, ∀ a : X, ∃ b > a, w b = f)
    (c : X → ℕ) :
    ∃ k i : ℕ, ∀ m : ℕ, ∀ a : X, ∃ b > a, c (nxt b) = k ∧ m ≤ w b i := by
  by_contra! h
  choose m a ha using h
  let s := fun n => a (Nat.unpair n).1 (Nat.unpair n).2
  obtain ⟨b,hb,he⟩ := hw (fun i => (Finset.range (i+1)).sup (fun k => m k i)) (topSeq s)
  let k := c (nxt b)
  have hu : a k k ≤ topSeq s := by simpa [s] using leTop s (Nat.pair k k)
  have hh := ha k k b (lt_of_le_of_lt hu hb) rfl
  rw [he] at hh
  exact (not_le_of_gt hh) (Finset.le_sup (f := fun j => m j k) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
private lemma reflectClub (P : ℕ → X → Prop) (hp : ∀ n a, ∃ b > a, P n b) :
    IsClub {a : X | (∃ b, b < a) ∧ ∀ n, ∀ b < a, ∃ d > b, nxt d < a ∧ P n d} := by
  constructor
  · intro d hd hn _ a ha
    obtain ⟨b,hb⟩ := hn
    obtain ⟨x,hx⟩ := (hd hb).1
    refine ⟨⟨x,lt_of_lt_of_le hx (ha.1 hb)⟩,?_⟩
    intro n b hb
    obtain ⟨y,hy,hby,hya⟩ := ha.exists_between hb
    obtain ⟨z,hz,hzy,hp'⟩ := (hd hy).2 n b hby
    exact ⟨z,hz,lt_of_lt_of_le hzy hya,hp'⟩
  · intro a
    choose f hf hfP using hp
    let s : ℕ → X := Nat.rec a (fun _ x => nxt (topSeq (fun n => nxt (f n x))))
    have hr (j n : ℕ) : nxt (f n (s j)) < s (j+1) := (leTop _ n).trans_lt (ltN _)
    have hn (j : ℕ) : s j < s (j+1) := (hf 0 (s j)).trans ((ltN _).trans (hr j 0))
    refine ⟨topSeq s, ⟨⟨a,(hn 0).trans_le (leTop s 1)⟩,?_⟩,leTop s 0⟩
    intro n b hb
    obtain ⟨j,hj⟩ : ∃ j, b < s j := by
      by_contra! h
      exact hb.not_ge (topLeast s h)
    exact ⟨f n (s j),hj.trans (hf _ _),(hr _ _).trans_le (leTop _ _), hfP _ _⟩
private def smallN (n : ℕ) : X := ⟨n, (Ordinal.natCast_lt_omega0 n).trans (by simp)⟩
private lemma injN : Function.Injective smallN := by
  intro a b h
  have hh : (a : Ordinal.{0}) = b := congrArg Subtype.val h
  exact_mod_cast hh
private def encodeF (f : ℕ → ℕ) : Set X := range (fun i => smallN (Nat.pair i (f i)))
private lemma encInj : Function.Injective encodeF := by
  intro f g h
  funext i
  have hm : smallN (Nat.pair i (f i)) ∈ encodeF g := h ▸ (show _ ∈ encodeF f from mem_range_self i)
  obtain ⟨j,hj⟩ := hm
  obtain ⟨e,v⟩ := Nat.pair_eq_pair.mp (injN hj)
  simpa [e] using v.symm
private lemma rows (g : X → Set X) (hg : ∀ A : Set X, IsStationary {a | g a = A ∩ Iio a}) :
    ∃ w : X → ℕ → ℕ, ∀ f : ℕ → ℕ, ∀ a : X, ∃ b > a, w b = f := by
  classical
  let w := fun b => Function.invFun encodeF (g b)
  refine ⟨w, fun f a => ?_⟩
  obtain ⟨b,hb,hc⟩ := hg (encodeF f) (tailClub (nxt (max a (topSeq smallN))))
  have hh : max a (topSeq smallN) < b := (ltN _).trans_le hc
  have he : encodeF f ⊆ Iio b := by
    rintro _ ⟨i,rfl⟩
    exact (leTop smallN _).trans_lt ((le_max_right _ _).trans_lt hh)
  change g b = encodeF f ∩ Iio b at hb
  rw [inter_eq_left.mpr he] at hb
  exact ⟨b,(le_max_left _ _).trans_lt hh, by dsimp [w]; rw [hb]; exact Function.leftInverse_invFun encInj _⟩
private def Good (g : X → Set X) (w : X → ℕ → ℕ) (a : X) := ∃ (i : ℕ) (s : ℕ → X), StrictMono (nxt ∘ s) ∧ (∀ n, nxt (s n) < a) ∧ (∀ b < a, ∃ n, b < nxt (s n)) ∧ (∀ n, s n ∈ g a) ∧ ∀ n, n ≤ w (s n) i
private lemma makeGood {g : X → Set X} {w : X → ℕ → ℕ} {a : X} {i : ℕ} (hn : ∃ b, b < a)
    (h : ∀ n, ∀ b < a, ∃ d > b, nxt d < a ∧ d ∈ g a ∧ n ≤ w d i) : Good g w a := by
  classical
  obtain ⟨b,hb⟩ := hn
  haveI : Nonempty (Iio a) := ⟨⟨b,hb⟩⟩
  haveI := enumCount a
  obtain ⟨e,he⟩ := exists_surjective_nat (Iio a)
  choose f hf hfa hfg hfw using fun n (x : Iio a) => h n x.val x.property
  let t : ℕ → Iio a := Nat.rec (e 0) (fun n x => ⟨nxt (f n (max x (e n))), hfa _ _⟩)
  let s := fun n => f n (max (t n) (e n))
  have ht (n : ℕ) : nxt (s n) = (t (n+1)).val := rfl
  refine ⟨i,s,strictMono_nat_of_lt_succ ?_,fun n => hfa _ _,?_,fun n => hfg _ _,fun n => hfw _ _⟩
  · intro n
    change nxt (s n) < nxt (s (n+1))
    rw [ht n]
    exact (show (t (n+1)).val ≤ (max (t (n+1)) (e (n+1))).val from le_max_left (t (n+1)) _).trans_lt ((hf _ _).trans (ltN _))
  · intro b hb
    obtain ⟨n,hn⟩ := he (⟨b,hb⟩ : Iio a)
    refine ⟨n,?_⟩
    have hh : b ≤ (max (t n) (e n)).val := by simpa [hn] using (show (e n).val ≤ (max (t n) (e n)).val from le_max_right _ (e n))
    exact hh.trans_lt ((hf _ _).trans (ltN _))

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25979.main := by
  classical
  haveI : Nonempty X := ⟨smallN 0⟩
  rintro ⟨g,hg⟩
  obtain ⟨w,hw⟩ := rows g hg
  let C := {a : X | Good g w a}
  choose i s hs hb hf hm hn using fun a : C => a.property
  let L : LadderSystem :=
    { carrier := C
      ladder := fun a => nxt ∘ s a
      strict := hs
      below := hb
      cofinal := hf
      isolated := by
        intro a n h
        let y : C := ⟨nxt (s a n),h⟩
        obtain ⟨m,hm'⟩ := hf y (s a n) (ltN _)
        exact (hb y m).not_ge (nxtLe hm') }
  refine ⟨L,?_⟩
  intro h
  let A : ℕ → Set L.carrier := fun j => {a | i a = j}
  have hA (j : ℕ) : Colorable L (A j) := by
    refine ⟨fun x => w (Function.invFun nxt x) j,?_⟩
    intro a ha k
    change i a = j at ha
    subst j
    refine ⟨k,fun n hnk => ?_⟩
    change k ≤ w (Function.invFun nxt (nxt (s a n))) (i a)
    rw [Function.leftInverse_invFun nxtInj]
    exact hnk.trans (hn a n)
  obtain ⟨c,hc⟩ := h A hA
  obtain ⟨k,j,hj⟩ := escape w hw c
  let D := {d : X | c (nxt d) = k}
  obtain ⟨a,hguess,ha,hcl⟩ := hg D (reflectClub (fun n d => c (nxt d) = k ∧ n ≤ w d j) hj)
  change g a = D ∩ Iio a at hguess
  have hgood : Good g w a := by
    apply makeGood (i := j) ha
    intro n b hb'
    obtain ⟨d,hd,hda,he,hw'⟩ := hcl n b hb'
    refine ⟨d,hd,hda,?_,hw'⟩
    rw [hguess]
    exact ⟨he,(ltN _).trans hda⟩
  let y : C := ⟨a,hgood⟩
  obtain ⟨m,hh⟩ := hc y (mem_iUnion.mpr ⟨i y,rfl⟩) (k+1)
  have hv := hm y m
  change s y m ∈ g a at hv
  rw [hguess] at hv
  have he : c (nxt (s y m)) = k := hv.1
  have hh' : k+1 ≤ c (nxt (s y m)) := hh m le_rfl
  omega
