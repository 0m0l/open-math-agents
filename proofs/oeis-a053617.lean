import OMAStatements.S_oeis_a053617
import Mathlib

-- Problem: A053617. Permutations avoiding 1234 and 1324.
-- Credit: @yxchen-leo with Codex (GPT-6)
-- Background: Albert et al., arXiv:1510.00269, Section 5.2.
-- For the complement and related avoidance classes see desk notes
-- by @12fn and @HamsaOmar-dev. The proof below works from the definitions.

/- The proof has four parts. First encode permutations by two three-letter
   words and enforce the path constraints, including reflection by inversion.
   Next derive the transfer system, then exclude a quadratic relation by
   reduction modulo two. Arithmetic.via_square gives an arithmetic obstruction
   to a differential equation under a local analytic representation. Finally
   Layers.H_local constructs that representation from the transfer system. -/

namespace Avoidance
open OMA.S_oeis_a053617 Finset
variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def avoids (σ : Perm n) :=
  occ σ ![1, 2, 3, 4] = 0 ∧ occ σ ![1, 3, 2, 4] = 0

def comp (σ : Perm n) := σ.trans Fin.revPerm

def good (π : Perm n) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    π l < π j → π j < π i → π l < π k → π k < π i → False

theorem ccomp (σ : Perm n) : comp (comp σ) = σ := by
  ext i
  simp [comp]

theorem occ_iff (σ : Perm n) (q : Fin 4 → ℕ) :
    occ σ q ≠ 0 ↔ ∃ t : Fin 4 → Fin n, (∀ i j, i<j → t i<t j) ∧
      ∀ i j, (σ (t i) < σ (t j) ↔ q i < q j) := by
  simp [occ,← Finset.card_pos,Finset.Nonempty]

set_option maxHeartbeats 800000 in
theorem good_iff (σ : Perm n) : good (comp σ) ↔ avoids σ := by
  constructor
  · intro hg
    constructor
    · by_contra he
      obtain ⟨t,ht,hp⟩ := (occ_iff _ _).mp he
      apply hg (t 0) (t 1) (t 2) (t 3) (ht _ _ (by decide)) (ht _ _ (by decide)) (ht _ _ (by decide))
      all_goals simp only [comp,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev,hp];decide
    · by_contra he
      obtain ⟨t,ht,hp⟩ := (occ_iff _ _).mp he
      apply hg (t 0) (t 1) (t 2) (t 3) (ht _ _ (by decide)) (ht _ _ (by decide)) (ht _ _ (by decide))
      all_goals simp only [comp,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev,hp];decide
  · rintro ⟨h1,h2⟩ i j k l hij hjk hkl hlj hji hlk hki
    simp only [comp,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev] at hlj hji hlk hki
    have ht : ∀ a b : Fin 4, a < b → ![i,j,k,l] a < ![i,j,k,l] b := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp <;> omega
    rcases lt_or_gt_of_ne (σ.injective.ne hjk.ne) with h|h
    · apply (occ_iff _ _).mpr _ h1
      refine ⟨_,ht,?_⟩
      intro a b
      fin_cases a <;> fin_cases b <;> simp <;> omega
    · apply (occ_iff _ _).mpr _ h2
      refine ⟨_,ht,?_⟩
      intro a b
      fin_cases a <;> fin_cases b <;> simp <;> omega



open scoped Classical

noncomputable def allGood (n : ℕ) := univ.filter (@good n)
theorem count_good (n : ℕ) : a n = (allGood n).card := by
  apply Finset.card_bij (fun σ _ => comp σ)
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _,(good_iff _).mpr (mem_filter.mp hσ).2⟩
  · intro σ _ τ _ he
    simpa only [ccomp] using congrArg comp he
  · intro σ hσ
    have hh := (good_iff (comp σ)).mp (by rw [ccomp];exact (mem_filter.mp hσ).2)
    exact ⟨comp σ,mem_filter.mpr ⟨mem_univ _,hh⟩, ccomp σ⟩

theorem good_inv {π : Perm n} (h : good π) : good π.symm := by
  intro i j k l hij hjk hkl hlj hji hlk hki
  rcases lt_or_gt_of_ne (π.symm.injective.ne hjk.ne) with ht|ht
  · apply h _ _ _ _ hlj ht hki <;> simp only [Equiv.apply_symm_apply] <;> omega
  · apply h _ _ _ _ hlk ht hji <;> simp only [Equiv.apply_symm_apply] <;> omega

noncomputable def invols (n : ℕ) := (allGood n).filter (fun π => π.symm = π)
theorem parity (n : ℕ) : (a n:ZMod 2) = ((invols n).card : ZMod 2) := by
  let s := (allGood n).filter (fun π => π.symm ≠ π)
  have h : ∑ _π ∈ s, (1:ZMod 2) = 0 := by
    apply Finset.sum_involution (fun π _ => π.symm)
    · intros;decide
    · intro π hπ _
      exact (mem_filter.mp hπ).2
    · intros; rfl
    · intro π hπ
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hπ
      apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨mem_univ _,good_inv (mem_filter.mp h₁).2⟩,
        by rw [Equiv.symm_symm];exact Ne.symm h₂⟩
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have he : (invols n).card + s.card = (allGood n).card :=
    Finset.card_filter_add_card_filter_not _
  rw [count_good,←he,Nat.cast_add,h,add_zero]



def upper (π : Perm n) (i : Fin n) := ∀ j < i, π j < π i
def lower (π : Perm n) (i : Fin n) := ∀ j > i, π i < π j
def mid (π : Perm n) (i : Fin n) := ¬upper π i ∧ ¬lower π i
def down (π : Perm n) (i : Fin n) := ¬upper π i ∧ lower π i

theorem trich (π : Perm n) (i : Fin n) : upper π i ∨ down π i ∨ mid π i := by
  unfold down mid
  tauto

theorem up_wit {π : Perm n} {i : Fin n} (h : ¬upper π i) :
    ∃ j, upper π j ∧ j < i ∧ π i < π j := by
  unfold upper at h
  push Not at h
  obtain ⟨j,hji,hij⟩ := h
  have h' := lt_of_le_of_ne hij (π.injective.ne (Ne.symm hji.ne))
  let S := univ.filter (fun x => π i < π x)
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  let k := S.min' hs
  have hk : π i < π k := (mem_filter.mp (S.min'_mem hs)).2
  refine ⟨k,?_,lt_of_le_of_lt (S.min'_le _ (mem_filter.mpr ⟨mem_univ j,h'⟩)) hji,hk⟩
  intro l hl
  by_contra! he
  have : k ≤ l := S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hk.trans_le he⟩)
  exact this.not_gt hl

theorem down_wit {π : Perm n} {i : Fin n} (h : ¬lower π i) :
    ∃ j, down π j ∧ i < j ∧ π j < π i := by
  unfold lower at h
  push Not at h
  obtain ⟨j,hij,hji⟩ := h
  have h' := lt_of_le_of_ne hji (π.injective.ne (Ne.symm hij.ne))
  let S := univ.filter (fun x => π x < π i)
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  let k := S.max' hs
  have hk : π k < π i := (mem_filter.mp (S.max'_mem hs)).2
  have hi : i < k := lt_of_lt_of_le hij (S.le_max' _ (mem_filter.mpr ⟨mem_univ j,h'⟩))
  refine ⟨k,⟨fun hu => hk.asymm (hu _ hi),?_⟩,hi,hk⟩
  intro l hl
  by_contra! he
  have : l ≤ k := S.le_max' _ (mem_filter.mpr ⟨mem_univ _,he.trans_lt hk⟩)
  exact this.not_gt hl

theorem inc_mid {π : Perm n} (g : good π) {i j : Fin n}
    (hi : mid π i) (hj : mid π j) (h : i<j) : π i < π j := by
  obtain ⟨l,_,hl,hli⟩ := up_wit hi.1
  obtain ⟨r,_,hr,hrj⟩ := down_wit hj.2
  by_contra! he
  exact g _ _ _ _ hl h hr (hrj.trans_le he) hli hrj (he.trans_lt hli)

theorem crossing_criterion (π : Perm n) : good π ↔
    (∀ i j, mid π i → mid π j → i<j → π i<π j) ∧
    (∀ i j k l, upper π i → mid π j → mid π k → down π l →
      i < j → j < k → k < l → π k < π i → π l < π j → False) := by
  constructor
  · intro hg
    refine ⟨fun _ _ => inc_mid hg,?_⟩
    intro i j k l _ hj hk _ hij hjk hkl hki hlj
    have H := inc_mid hg hj hk hjk
    exact hg i j k l hij hjk hkl hlj (H.trans hki) (hlj.trans H) hki
  · rintro ⟨_,h⟩ i j k l hij hjk hkl hlj hji hlk hki
    have hmj : mid π j := ⟨fun u => hji.asymm (u _ hij),fun u => hlj.asymm (u _ (hjk.trans hkl))⟩
    have hmk : mid π k := ⟨fun u => hki.asymm (u _ (hij.trans hjk)),fun u => hlk.asymm (u _ hkl)⟩
    have hup : ∃ a, upper π a ∧ a ≤ i ∧ π i ≤ π a := by
      by_cases hi : upper π i
      · exact ⟨i,hi,le_rfl,le_rfl⟩
      obtain ⟨a,ha,hai,hia⟩ := up_wit hi
      exact ⟨a,ha,hai.le,hia.le⟩
    have hdn : ∃ b, down π b ∧ l ≤ b ∧ π b ≤ π l := by
      by_cases hl : lower π l
      · exact ⟨l,⟨fun hu => hlk.asymm (hu _ hkl), hl⟩,le_rfl,le_rfl⟩
      obtain ⟨b,hb,hlb,hbl⟩ := down_wit hl
      exact ⟨b,hb,hlb.le,hbl.le⟩
    obtain ⟨a,ha,hai,hia⟩ := hup
    obtain ⟨b,hb,hlb,hbl⟩ := hdn
    exact h a j k b ha hmj hmk hb (hai.trans_lt hij) hjk (hkl.trans_le hlb)
      (hki.trans_le hia) (hbl.trans_lt hlj)



abbrev Hue := Fin 3
abbrev U : Hue := 0
abbrev D : Hue := 1
abbrev M : Hue := 2
abbrev Word (n : ℕ) := Fin n → Hue

def slots (w : Word n) (a : Hue) := univ.filter (fun i => w i = a)
def cnt (w : Word n) (a : Hue) := (slots w a).card
def before (w : Word n) (a : Hue) (i : Fin n) := ((slots w a).filter (· < i)).card

variable {w z : Word n} {a : Hue} {i j k l : Fin n}

theorem before_mono (w : Word n) (a : Hue) (h : i ≤ j) : before w a i ≤ before w a j :=
  card_le_card (fun _ hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 h⟩)

theorem before_lt (hi : w i = a) (h : i < j) : before w a i < before w a j := by
  apply card_lt_card
  constructor
  · exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 h⟩
  · intro he
    have hi' : i ∈ (slots w a).filter (· < j) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,h⟩
    exact lt_irrefl i (mem_filter.mp (he hi')).2

theorem before_bound (hi : w i = a) : before w a i < cnt w a := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun he => ?_⟩
  exact lt_irrefl i (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ _,hi⟩))).2

theorem before_le (w : Word n) (a : Hue) (i : Fin n) : before w a i ≤ cnt w a :=
  card_filter_le _ _

theorem before_inj (hi : w i = a) (hj : w j = a) (e : before w a i = before w a j) :
    i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((before_lt hi h).ne e).elim
  · exact h
  · exact ((before_lt hj h).ne e.symm).elim

theorem slot_exists {k : ℕ} (h : k < cnt w a) : ∃ i, w i = a ∧ before w a i = k := by
  let v (i : ↥(slots w a)) : Fin (cnt w a) :=
    ⟨before w a i.val, before_bound (mem_filter.mp i.property).2⟩
  have hv : Function.Injective v := by
    intro i j e
    exact Subtype.ext (before_inj (mem_filter.mp i.property).2 (mem_filter.mp j.property).2
      (congrArg Fin.val e))
  have hb : Function.Bijective v := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hv,by rw [Fintype.card_fin,Fintype.card_coe];rfl⟩
  obtain ⟨i,hi⟩ := hb.surjective ⟨k,h⟩
  exact ⟨i.val,(mem_filter.mp i.property).2,congrArg Fin.val hi⟩

def paired (w z : Word n) (i j : Fin n) :=
  w i = z j ∧ before w (w i) i = before z (w i) j

theorem paired_inj (h : paired w z i j) (g : paired w z i k) : j=k :=
  before_inj h.1.symm g.1.symm (h.2.symm.trans g.2)

theorem paired_symm (h : paired w z i j) : paired z w j i :=
  ⟨h.1.symm,by rw [←h.1];exact h.2.symm⟩

def standard (w z : Word n) (π : Perm n) := ∀ i, paired w z i (π i)
theorem matched (h : ∀ a, cnt w a = cnt z a) : ∃ π, standard w z π := by
  have hm (i : Fin n) : ∃ j, paired w z i j := by
    obtain ⟨j,hj,he⟩ := slot_exists (w:=z) (a:=w i) (k:=before w (w i) i)
      (by rw [← h];exact before_bound rfl)
    exact ⟨j,hj.symm,he.symm⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro i j he
    exact paired_inj (paired_symm (hf i)) (by rw [he];exact paired_symm (hf j))
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),hf⟩



variable {π : Perm n}
theorem standard.of_inc (π : Perm n) (w : Word n)
    (hi : ∀ i j, w i = w j → i < j → π i < π j) :
    standard w (w ∘ π.symm) π := by
  intro i
  refine ⟨by simp,?_⟩
  unfold before slots
  apply Finset.card_bij' (fun j _ => π j) (fun j _ => π.symm j)
  · intro j hj
    simp at hj ⊢
    exact ⟨hj.1,hi j i hj.1 hj.2⟩
  · intro j hj
    simp at hj ⊢
    refine ⟨hj.1,?_⟩
    rcases lt_trichotomy (π.symm j) i with h|h|h
    · exact h
    · have h' := congrArg π h
      rw [Equiv.apply_symm_apply] at h'
      exact (hj.2.ne h').elim
    · have h' := hi _ _ hj.1.symm h
      rw [Equiv.apply_symm_apply] at h'
      exact (h'.asymm hj.2).elim
  · simp
  · simp

theorem standard.inc (p : standard w z π) (h : w i = w j) (hl : i < j) : π i < π j := by
  by_contra! e
  have hh := before_lt (w:=w) (i:=i) rfl hl
  have hj := (p j).2
  rw [←h] at hj
  rw [(p i).2,hj] at hh
  exact hh.not_ge (before_mono _ _ e)

theorem standard.count (p : standard w z π) (a : Hue) : cnt w a = cnt z a := by
  unfold cnt slots
  apply Finset.card_bij' (fun j _ => π j) (fun j _ => π.symm j)
  · intro j hj
    simpa [←(p j).1] using (mem_filter.mp hj).2
  · intro j hj
    have h := (p (π.symm j)).1
    rw [Equiv.apply_symm_apply] at h
    exact mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hj).2⟩
  · simp
  · simp

theorem left_exists (p : standard w z π) (hj : w j ≠ a) :
    before z a (π j) < before w a i ↔ ∃ l, w l=a ∧ l < i ∧ π j<π l := by
  constructor
  · intro h
    obtain ⟨l,hl,he⟩ := slot_exists (h.trans_le (before_le w a i))
    have hc := (p l).2
    rw [hl,he] at hc
    refine ⟨l,hl,?_,?_⟩
    · by_contra! h'
      exact h.not_ge (he ▸ before_mono w a h')
    · rcases lt_trichotomy (π j) (π l) with h'|h'|h'
      · exact h'
      · exact (hj ((congrArg w (π.injective h')).trans hl)).elim
      have hh := before_lt (((p l).1.symm).trans hl) h'
      exact (hh.ne hc.symm).elim
  · rintro ⟨l,hl,hli,hjl⟩
    have hh := (p l).2
    rw [hl] at hh
    exact (before_mono z a hjl.le).trans_lt (hh ▸ before_lt hl hli)

theorem right_exists (p : standard w z π) (hi : w i ≠ a) :
    before w a i < before z a (π j) ↔ ∃ l, w l=a ∧ i < l ∧ π l<π j := by
  have hp : standard z w π.symm := by
    intro r
    simpa using paired_symm (p (π.symm r))
  have hh := left_exists hp (i:=π j) (j:=π i) (a:=a) (by rw [←(p i).1];exact hi)
  rw [Equiv.symm_apply_apply] at hh
  rw [hh]
  constructor
  · rintro ⟨l,hl,hlj,hil⟩
    refine ⟨π.symm l,?_,hil,by simpa using hlj⟩
    rw [(p _).1,Equiv.apply_symm_apply,hl]
  · rintro ⟨l,hl,hil,hlj⟩
    exact ⟨π l,(p l).1.symm.trans hl,hlj,by simpa using hil⟩



noncomputable def coloring (π : Perm n) (i : Fin n) : Hue :=
  if upper π i then U else if lower π i then D else M

theorem isU : coloring π i = U ↔ upper π i := by
  by_cases h : upper π i <;> by_cases h' : lower π i <;> simp [coloring,U,D,M,h,h'] <;> decide
theorem isD : coloring π i = D ↔ down π i := by
  by_cases h : upper π i <;> by_cases h' : lower π i <;> simp [coloring,U,D,M,down,h,h'] <;> decide
theorem isM : coloring π i = M ↔ mid π i := by
  by_cases h : upper π i <;> by_cases h' : lower π i <;> simp [coloring,U,D,M,mid,h,h'] <;> decide

theorem hue_cases (a : Hue) : a = U ∨ a = D ∨ a = M := by fin_cases a <;> decide
noncomputable def code (π : Perm n) : Word n × Word n :=
  (coloring π,coloring π ∘ π.symm)
theorem std_code (g : good π) : standard (code π).1 (code π).2 π := by
  apply standard.of_inc
  intro i j he hj
  rcases hue_cases (coloring π i) with h|h|h
  · exact (isU.mp (he.symm.trans h)) i hj
  · exact (isD.mp h).2 j hj
  · exact inc_mid g (isM.mp h) (isM.mp (he.symm.trans h)) hj

def rules (w z : Word n) (π : Perm n) :=
  (∀ i, w i ≠ U → before z U (π i) < before w U i) ∧
  (∀ i, w i = M → before w D i < before z D (π i)) ∧
  ∀ i j, w i = M → w j = M → i<j →
    before w U i ≤ before z U (π j) ∨ before z D (π i) ≤ before w D j

theorem code_rules (g : good π) : rules (code π).1 (code π).2 π := by
  have h := std_code g
  let w := (code π).1
  have hu (i : Fin n) : w i = U ↔ upper π i := isU
  have hd (i : Fin n) : w i = D ↔ down π i := isD
  have hm (i : Fin n) : w i = M ↔ mid π i := isM
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨l,hl,hli,hil⟩ := up_wit (fun h' => hi ((hu i).mpr h'))
    exact (left_exists h hi).mpr ⟨l,(hu _).mpr hl,hli,hil⟩
  · intro i hi
    obtain ⟨l,hl,hil,hli⟩ := down_wit ((hm _).mp hi).2
    exact (right_exists h (a:=D) (by rw [hi];decide)).mpr ⟨l,(hd _).mpr hl,hil,hli⟩
  · intro i j hi hj hij
    by_contra! hn
    obtain ⟨l,hl,hli,hjl⟩ := (left_exists h (a:=U) (j:=j) (by rw [hj];decide)).mp hn.1
    obtain ⟨r,hr,hjr,hri⟩ := (right_exists h (a:=D) (i:=j) (by rw [hj];decide)).mp hn.2
    exact ((crossing_criterion _).mp g).2 _ _ _ _ ((hu _).mp hl) ((hm _).mp hi)
      ((hm _).mp hj) ((hd _).mp hr) hli hij hjr hjl hri



theorem rules.upper_iff (h : rules w z π) (p : standard w z π) : w i = U ↔ upper π i := by
  constructor
  · intro hi j hj
    by_cases hj' : w j = U
    · exact p.inc (hj'.trans hi.symm) hj
    have hu := (h.1 j hj').trans_le (before_mono w U hj.le)
    have hh := (p i).2
    rw [hi] at hh
    rw [hh] at hu
    by_contra! he
    exact hu.not_ge (before_mono _ _ he)
  · intro hi
    by_contra hn
    obtain ⟨l,_,hl,he⟩ := (left_exists p hn).mp (h.1 _ hn)
    exact he.asymm (hi l hl)

theorem rules.down_iff (h : rules w z π) (p : standard w z π) : w i = D ↔ down π i := by
  constructor
  · intro hi
    refine ⟨fun hu => (by decide : D ≠ U) (hi.symm.trans ((h.upper_iff p).mpr hu)),?_⟩
    intro j hj
    rcases hue_cases (w j) with h'|h'|h'
    · exact (h.upper_iff p).mp h' i hj
    · exact p.inc (hi.trans h'.symm) hj
    · have hd := (before_mono w D hj.le).trans_lt (h.2.1 _ h')
      have hh := (p i).2
      rw [hi] at hh
      rw [hh] at hd
      by_contra! he
      exact hd.not_ge (before_mono _ _ he)
  · rintro ⟨hi,hd⟩
    rcases hue_cases (w i) with h'|h'|h'
    · exact (hi ((h.upper_iff p).mp h')).elim
    · exact h'
    obtain ⟨l,_,hl,he⟩ := (right_exists p (a:=D) (by rw [h'];decide)).mp (h.2.1 _ h')
    exact (he.asymm (hd l hl)).elim

theorem rules.recover (h : rules w z π) (p : standard w z π) : code π = (w,z) := by
  have hc : coloring π = w := by
    funext i
    rcases hue_cases (w i) with hi|hi|hi
    · exact ((isU.mpr ((h.upper_iff p).mp hi))).trans hi.symm
    · exact ((isD.mpr ((h.down_iff p).mp hi))).trans hi.symm
    · rcases hue_cases (coloring π i) with h'|h'|h'
      · exact h'.trans ((h.upper_iff p).mpr (isU.mp h')).symm
      · exact h'.trans ((h.down_iff p).mpr (isD.mp h')).symm
      · exact h'.trans hi.symm
  unfold code
  rw [hc]
  congr 1
  funext j
  simpa using (p (π.symm j)).1

theorem rules.good_perm (h : rules w z π) (p : standard w z π) : good π := by
  have he : coloring π = w := congrArg Prod.fst (h.recover p)
  have hm (i) : mid π i → w i = M := by rw [←he];exact isM.mpr
  apply (crossing_criterion _).mpr
  refine ⟨fun i j hi hj => p.inc ((hm i hi).trans (hm j hj).symm),?_⟩
  intro i j k l hi hj hk hl hij hjk hkl hki hlj
  have hu := (left_exists p (i:=j) (j:=k) (a:=U) (by rw [hm k hk];decide)).mpr
    ⟨i,(h.upper_iff p).mpr hi,hij,hki⟩
  have hd := (right_exists p (i:=k) (j:=j) (a:=D) (by rw [hm k hk];decide)).mpr
    ⟨l,(h.down_iff p).mpr hl,hkl,hlj⟩
  exact (h.2.2 j k (hm _ hj) (hm _ hk) hjk).elim hu.not_ge hd.not_ge



def valid (w z : Word n) : Prop :=
  (∀ a, cnt w a = cnt z a) ∧
  (∀ i j, paired w z i j → w i ≠ U → before z U j < before w U i) ∧
  (∀ i j, paired w z i j → w i = M → before w D i < before z D j) ∧
  (∀ i j k l, paired w z i j → paired w z k l → w i = M → w k = M → i < k →
    before w U i ≤ before z U l ∨ before z D j ≤ before w D k)

theorem valid_iff (p : standard w z π) : valid w z ↔ rules w z π := by
  constructor
  · rintro ⟨_,h1,h2,h3⟩
    exact ⟨fun i => h1 _ _ (p i),fun i => h2 _ _ (p i), fun i j => h3 _ _ _ _ (p i) (p j)⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨p.count,?_,?_,?_⟩
    · intro i j h
      rw [paired_inj h (p i)]
      exact h1 _
    · intro i j h
      rw [paired_inj h (p i)]
      exact h2 _
    · intro i j k l h g
      rw [paired_inj h (p i),paired_inj g (p k)]
      exact h3 _ _

noncomputable def paths (n : ℕ) :=
  univ.filter (fun wz : Word n × Word n => valid wz.1 wz.2)

theorem count_paths (n : ℕ) : OMA.S_oeis_a053617.a n = (paths n).card := by
  rw [count_good]
  apply Finset.card_bij (fun π _ => code π)
  · intro π hπ
    have hg : good π := (mem_filter.mp hπ).2
    exact mem_filter.mpr ⟨mem_univ _,(valid_iff (std_code hg)).mpr (code_rules hg)⟩
  · intro π hp τ ht e
    have h₁ := std_code (π:=π) (mem_filter.mp hp).2
    have h₂ := std_code (π:=τ) (mem_filter.mp ht).2
    rw [e] at h₁
    apply Equiv.ext
    intro i
    exact paired_inj (h₁ _) (h₂ _)
  · rintro ⟨w,z⟩ h
    have hv : valid w z := (mem_filter.mp h).2
    obtain ⟨π,hπ⟩ := matched hv.1
    have hr := (valid_iff hπ).mp hv
    exact ⟨π,mem_filter.mpr ⟨mem_univ _,hr.good_perm hπ⟩,hr.recover hπ⟩



abbrev L := List Hue
abbrev u (x : L) := x.count U
abbrev d (x : L) := x.count D
abbrev m (x : L) := x.count M
def atL (x : L) (a : Hue) (p : L) := ∃ y, x=p++a::y

theorem count_take (w : Word n) (a : Hue) (k : ℕ) (h : k≤n) :
    ((List.ofFn w).take k).count a = ((slots w a).filter (fun i => i.val<k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j : Fin n := ⟨k,h⟩
    rw [List.take_succ_eq_append_getElem (by simp;exact h), List.count_append,
      List.count_singleton,List.getElem_ofFn,ih (by omega)]
    simp only [beq_iff_eq]
    change _ + (if w j = a then _ else _) = _
    by_cases hj : w j = a
    · have he : (slots w a).filter (fun i => i.val<k+1) =
          insert j ((slots w a).filter (fun i => i.val<k)) := by
        ext i
        simp only [mem_filter,mem_insert,slots,mem_univ,true_and]
        by_cases hi : i=j
        · subst i; simp [hj,j]
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          simp only [hi,false_or]
          exact and_congr_right' (by omega)
      rw [he,card_insert_of_notMem (by simp [j]),if_pos hj]
    · have he : (slots w a).filter (fun i => i.val<k+1) =
          (slots w a).filter (fun i => i.val<k) := by
        ext i
        simp only [mem_filter,slots,mem_univ,true_and]
        by_cases hi : i=j
        · subst i; simp [hj]
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          exact and_congr_right' (by omega)
      rw [he,if_neg hj,add_zero]

theorem count_of (w : Word n) (a : Hue) : (List.ofFn w).count a = cnt w a := by
  have he := count_take w a n le_rfl
  rw [List.take_of_length_le (by simp),filter_true_of_mem (fun i _ => i.isLt)] at he
  exact he

abbrev pre (w : Word n) (i : Fin n) := (List.ofFn w).take i.val
theorem before_eq (w : Word n) (a : Hue) (i : Fin n) :
    (pre w i).count a = before w a i := count_take w a i.val i.isLt.le

theorem at_pre (w : Word n) (i : Fin n) : atL (List.ofFn w) (w i) (pre w i) := by
  have h := List.take_append_drop i.val (List.ofFn w)
  rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn] at h
  exact ⟨_,h.symm⟩

theorem exists_pre {p : L} (h : atL (List.ofFn w) a p) : ∃ i, w i=a ∧ p=pre w i := by
  obtain ⟨l,hl⟩ := h
  have hi : p.length<n := by
    have := congrArg List.length hl
    simp only [List.length_ofFn,List.length_append,List.length_cons] at this
    omega
  refine ⟨⟨p.length,hi⟩,?_,?_⟩
  · have hh : ((List.ofFn w)[p.length]'(by simp;exact hi)) = a := by
      simp [hl]
    rwa [List.getElem_ofFn] at hh
  · unfold pre
    rw [hl]
    exact List.take_left.symm

theorem len (x : L) : x.length = u x + d x + m x := by
  induction x with
  | nil => simp [u,d,m]
  | cons i x ih =>
    fin_cases i <;> simp [u,d,m,List.count_cons,U,D,M] at ih ⊢ <;> omega



def regular (h k : ℕ) (x y : L) : Prop :=
  ∀ p q, atL x D p → atL y D q → d p = k+d q → u q < h+u p

def mark (x y p q : L) := atL x M p ∧ atL y M q ∧ m p=m q

def clearMark (h k : ℕ) (p q : L) :=
  u q < h+u p ∧ d p < k+d q ∧ (h ≤ u q ∨ k ≤ d p)

def later (h k : ℕ) (p q r s : L) :=
  h+u p ≤ u s ∨ k+d q ≤ d r

def walk (h k : ℕ) (x y : L) : Prop :=
  h+u x = u y ∧ k+d y = d x ∧ m x=m y ∧ regular h k x y ∧
    (∀ p q, mark x y p q → clearMark h k p q) ∧
    (∀ p q r s, mark x y p q → mark x y r s → m p < m r → later h k p q r s)

theorem mark_exists {p q : L} (h : mark (List.ofFn w) (List.ofFn z) p q) :
    ∃ i j, w i = M ∧ paired w z i j ∧ p=pre w i ∧ q=pre z j := by
  obtain ⟨i,hi,rfl⟩ := exists_pre h.1
  obtain ⟨j,hj,rfl⟩ := exists_pre h.2.1
  have he := h.2.2
  simp only [m,before_eq] at he
  exact ⟨i,j,hi,⟨hi.trans hj.symm,by rw [hi];exact he⟩,rfl,rfl⟩

theorem mark_pre (h : paired w z i j) (a : w i = M) :
    mark (List.ofFn w) (List.ofFn z) (pre w i) (pre z j) := by
  have hi := at_pre w i
  have hj := at_pre z j
  rw [a] at hi
  rw [← h.1,a] at hj
  have hh := h.2
  rw [a] at hh
  exact ⟨hi,hj,by simp only [m,before_eq,hh]⟩

theorem valid_walk (w z : Word n) :
    valid w z ↔ walk 0 0 (List.ofFn w) (List.ofFn z) := by
  constructor
  · rintro ⟨hc,hU,hD,hM⟩
    refine ⟨by simp [u,count_of,hc],by simp [d,count_of,hc],by simp [m,count_of,hc],?_,?_,?_⟩
    · intro p q hp hq he
      obtain ⟨i,hi,rfl⟩ := exists_pre hp
      obtain ⟨j,hj,rfl⟩ := exists_pre hq
      simp only [d,before_eq,zero_add] at he
      have hh := hU i j ⟨hi.trans hj.symm,by rw [hi];exact he⟩ (by rw [hi];decide)
      simpa only [u,before_eq,zero_add] using hh
    · intro p q h
      obtain ⟨i,j,hi,hij,rfl,rfl⟩ := mark_exists h
      simp only [clearMark,u,d,before_eq,zero_add]
      exact ⟨hU i j hij (by rw [hi];decide),hD i j hij hi,Or.inl (Nat.zero_le _)⟩
    · intro p q r s h g he
      obtain ⟨i,j,hi,hij,rfl,rfl⟩ := mark_exists h
      obtain ⟨k,l,hk,hkl,rfl,rfl⟩ := mark_exists g
      simp only [m,before_eq] at he
      have hik : i < k := by by_contra! hn;exact he.not_ge (before_mono _ _ hn)
      simpa only [later,u,d,before_eq,zero_add] using hM _ _ _ _ hij hkl hi hk hik
  · rintro ⟨hu,hd,hm,hr,hc,hl⟩
    simp only [u,d,m,count_of,zero_add] at hu hd hm
    refine ⟨?_,?_,?_,?_⟩
    · intro b
      rcases hue_cases b with rfl|rfl|rfl
      · exact hu
      · exact hd.symm
      · exact hm
    · intro i j hij hi
      rcases hue_cases (w i) with hi'|hi'|hi'
      · contradiction
      · have h₁ := at_pre w i
        have h₂ := at_pre z j
        have h₃ := hij.2
        rw [hi'] at h₁ h₃
        rw [←hij.1,hi'] at h₂
        simpa only [u,before_eq,zero_add] using hr _ _ h₁ h₂ (by simp [d,before_eq,h₃])
      · simpa only [u,before_eq,zero_add] using (hc _ _ (mark_pre hij hi')).1
    · intro i j hij hi
      simpa only [d,before_eq,zero_add] using (hc _ _ (mark_pre hij hi)).2.1
    · intro i j k l hij hkl hi hk hik
      have hh := hl _ _ _ _ (mark_pre hij hi) (mark_pre hkl hk)
        (by simp only [m,before_eq];exact before_lt hi hik)
      simpa only [later,u,d,before_eq,zero_add] using hh



variable {x y p q r s : L} {h k H K : ℕ}
abbrev cut (p x : L) := p ++ M :: x
theorem cu (p x : L) : u (cut p x) = u p + u x := by simp [u,cut,U,M,List.count_cons]
theorem cd (p x : L) : d (cut p x) = d p + d x := by simp [d,cut,D,M,List.count_cons]
theorem cm (p x : L) : m (cut p x) = m p + (m x+1) := by simp [m,cut,List.count_cons]

theorem atL.le (ha : atL x a p) (b : Hue) : p.count b ≤ x.count b := by
  obtain ⟨y,rfl⟩ := ha
  rw [List.count_append]
  omega

theorem atL.lt (ha : atL x a p) : p.count a < x.count a := by
  obtain ⟨y,rfl⟩ := ha
  simp [List.count_cons]

theorem atL.cut_iff : atL (cut p x) a r ↔
    atL p a r ∨ (p=r ∧ a=M) ∨ ∃ t, atL x a t ∧ r=cut p t := by
  constructor
  · rintro ⟨y,hy⟩
    rcases List.append_eq_append_iff.mp hy with ⟨l,rfl,hl⟩|⟨l,rfl,hl⟩
    · cases l with
      | nil =>
        simp at hl
        exact Or.inr (Or.inl ⟨by simp,hl.1.symm⟩)
      | cons b l =>
        simp at hl
        obtain ⟨rfl,rfl⟩ := hl
        exact Or.inr (Or.inr ⟨l,⟨y,rfl⟩,rfl⟩)
    · cases l with
      | nil =>
        simp at hl
        exact Or.inr (Or.inl ⟨by simp,hl.1⟩)
      | cons b l =>
        simp at hl
        obtain ⟨rfl,rfl⟩ := hl
        exact Or.inl ⟨l,rfl⟩
  · rintro (⟨y,rfl⟩|⟨rfl,rfl⟩|⟨t,⟨y,rfl⟩,rfl⟩)
    · exact ⟨y ++ M::x,by simp [cut]⟩
    · exact ⟨x,rfl⟩
    · exact ⟨y,by simp [cut]⟩

theorem atD : atL (cut p x) D r ↔ atL p D r ∨ ∃ t, atL x D t ∧ r=cut p t := by
  rw [atL.cut_iff]
  simp [D,M]

theorem atM (hp : m p=0) :
    atL (cut p x) M r ↔ p=r ∨ ∃ t, atL x M t ∧ r=cut p t := by
  have he : ¬ atL p M r := fun h => (show m r < m p from h.lt).not_ge (by omega)
  simp [atL.cut_iff,he]

theorem mark_cut (hp : m p=0) (hq : m q=0) :
    mark (cut p x) (cut q y) r s ↔
    (p=r ∧ q=s) ∨ ∃ t v, mark x y t v ∧ r=cut p t ∧ s=cut q v := by
  unfold mark
  rw [atM hp,atM hq]
  constructor
  · rintro ⟨h1,h2,h3⟩
    rcases h1 with rfl|⟨t,ht,rfl⟩ <;> rcases h2 with rfl|⟨v,hv,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · rw [cm] at h3; omega
    · rw [cm] at h3; omega
    · rw [cm,cm] at h3
      exact Or.inr ⟨t,v,⟨ht,hv,by omega⟩,rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨t,v,⟨ht,hv,he⟩,rfl,rfl⟩)
    · exact ⟨Or.inl rfl,Or.inl rfl,by omega⟩
    · exact ⟨Or.inr ⟨_,ht,rfl⟩,Or.inr ⟨_,hv,rfl⟩,by rw [cm,cm];omega⟩



theorem reg_cut (hU : h+u p=H+u q) (hD : k+d q=K+d p) (hH : 0<H) :
    regular h k (cut p x) (cut q y) ↔ regular h k p q ∧ regular H K x y := by
  constructor
  · intro hr
    constructor
    · exact fun _ _ ha hb => hr _ _ (atD.mpr (.inl ha)) (atD.mpr (.inl hb))
    intro r s ha hb he
    have hn := hr _ _ (atD.mpr (.inr ⟨r,ha,rfl⟩)) (atD.mpr (.inr ⟨s,hb,rfl⟩))
      (by rw [cd,cd];omega)
    rw [cu,cu] at hn
    omega
  · rintro ⟨hp,hx⟩ r s ha hb he
    rcases atD.mp ha with hr|⟨t,ht,rfl⟩ <;> rcases atD.mp hb with hs|⟨v,hv,rfl⟩
    · exact hp _ _ hr hs he
    · have hdr : d r < d p := hr.lt
      rw [cd] at he
      omega
    · have hus : u s ≤ u q := hs.le U
      rw [cu]
      omega
    · rw [cd,cd] at he
      have hn := hx _ _ ht hv (by omega)
      rw [cu,cu]
      omega

theorem walk_cut (hp : m p=0) (hq : m q=0) (hU : h+u p=H+u q) (hD : k+d q=K+d p) :
    walk h k (cut p x) (cut q y) ↔
    0<H ∧ 0<K ∧ (h≤u q ∨ k≤d p) ∧ regular h k p q ∧ walk H K x y := by
  have hi : mark (cut p x) (cut q y) p q := (mark_cut hp hq).mpr (.inl ⟨rfl,rfl⟩)
  have lift {r s} (ht : mark x y r s) : mark (cut p x) (cut q y) (cut p r) (cut q s) :=
    (mark_cut hp hq).mpr (.inr ⟨r,s,ht,rfl,rfl⟩)
  unfold walk
  rw [cu,cu,cd,cd,cm,cm]
  constructor
  · rintro ⟨hu,hd,hm,hr,hc,hl⟩
    obtain ⟨hu₀,hd₀,ha⟩ := hc _ _ hi
    have hH : 0<H := by omega
    obtain ⟨hr₀,hr₁⟩ := (reg_cut hU hD hH).mp hr
    refine ⟨hH,by omega,ha,hr₀,by omega,by omega,by omega,hr₁,?_,?_⟩
    · intro r s he
      have hc' := hc _ _ (lift he)
      have hl' := hl _ _ _ _ hi (lift he) (by rw [cm];omega)
      unfold clearMark at *
      unfold later at hl'
      rw [cu,cu,cd,cd] at hc'
      rw [cu,cd] at hl'
      omega
    · intro r s t v he hg he'
      have hl' := hl _ _ _ _ (lift he) (lift hg) (by rw [cm,cm];omega)
      unfold later at *
      rw [cu,cu,cd,cd] at hl'
      omega
  · rintro ⟨hH,hK,ha,hr₀,hu,hd,hm,hr,hc,hl⟩
    refine ⟨by omega,by omega,by omega,(reg_cut hU hD hH).mpr ⟨hr₀,hr⟩,?_,?_⟩
    · intro r s he
      rcases (mark_cut hp hq).mp he with ⟨rfl,rfl⟩|⟨t,v,hv,rfl,rfl⟩
      · exact ⟨by omega,by omega,ha⟩
      · have hh := hc _ _ hv
        unfold clearMark at *
        rw [cu,cu,cd,cd]
        omega
    · intro r s t v he hg ht
      unfold later
      rcases (mark_cut hp hq).mp hg with ⟨rfl,rfl⟩|⟨a,b,hb,rfl,rfl⟩
      · omega
      rcases (mark_cut hp hq).mp he with ⟨rfl,rfl⟩|⟨c,e,he',rfl,rfl⟩
      · have hh := (hc _ _ hb).2.2
        rw [cu,cd]
        omega
      rw [cm,cm] at ht
      have hh := hl _ _ _ _ he' hb (by omega)
      unfold later at hh
      rw [cu,cu,cd,cd]
      omega



def meet (h k : ℕ) (p q : L) : Prop := h+u p=u q ∧ d p=k+1+d q
def cross (h k : ℕ) (x y : L) : Prop :=
  ∃ p q, p <+: x ∧ q <+: y ∧ meet h k p q

theorem cross_le {x y : L} {h k : ℕ} (hx : h+u x ≤ u y) (hy : k+1+d y ≤ d x) : cross h k x y := by
  generalize heq : x.length+y.length = N
  induction N using Nat.strong_induction_on generalizing x y with
  | h N ih =>
  by_cases hh : h+u x = u y
  · by_cases he : d x=k+1+d y
    · exact ⟨x,y,List.prefix_rfl,List.prefix_rfl,hh,he⟩
    cases x using List.reverseRecOn with
    | nil => simp [d] at hy
    | append_singleton t b =>
      have hu : u t ≤ u (t++[b]) := List.IsPrefix.count_le U (List.prefix_append _ _)
      have hd : d (t++[b]) ≤ d t + 1 := by simp [d,List.count_singleton];split <;> omega
      obtain ⟨p,q,hp,hq,hc⟩ := ih (t.length+y.length) (by simp at heq;omega) (x:=t) (y:=y) (by omega) (by omega) rfl
      exact ⟨p,q,hp.trans (List.prefix_append _ _),hq,hc⟩
  · cases y using List.reverseRecOn with
    | nil => simp [u] at hx hh;omega
    | append_singleton t b =>
      have hd : d t ≤ d (t++[b]) := List.IsPrefix.count_le D (List.prefix_append _ _)
      have hu : u (t++[b]) ≤ u t+1 := by simp [u,List.count_singleton];split <;> omega
      obtain ⟨p,q,hp,hq,hc⟩ := ih (x.length+t.length) (by simp at heq;omega) (x:=x) (y:=t) (by omega) (by omega) rfl
      exact ⟨p,q,hp,hq.trans (List.prefix_append _ _),hc⟩


theorem split_first (h : 0 < x.count a) : ∃ p r, x=p++a::r ∧ p.count a=0 := by
  induction x with
  | nil => simp at h
  | cons b x ih =>
    by_cases hb : b=a
    · exact ⟨[],x,by simp [hb],rfl⟩
    simp [List.count_cons,hb] at h
    obtain ⟨p,r,rfl,hp⟩ := ih (by simpa using h)
    exact ⟨b::p,r,rfl,by simp [List.count_cons,hb,hp]⟩

theorem split_last (h : 0 < x.count a) : ∃ p r, x=p++a::r ∧ r.count a=0 := by
  obtain ⟨p,r,he,hp⟩ := split_first (x:=x.reverse) (a:=a) (by simpa using h)
  refine ⟨r.reverse,p.reverse,?_,by simpa using hp⟩
  simpa using congrArg List.reverse he

theorem cross_iff (hend : d x ≤ k+d y) :
    cross h k x y ↔ ¬ regular h k x y := by
  constructor
  · rintro ⟨p,q,⟨r,rfl⟩,⟨s,rfl⟩,hu,hd⟩ hr
    simp only [d,List.count_append] at hend
    change d p+d r ≤ k+(d q+d s) at hend
    obtain ⟨a,b,hp,hb⟩ := split_last (a:=D) (x:=p) (by change 0<d p;omega)
    obtain ⟨c,e,hs,hc⟩ := split_first (a:=D) (x:=s) (by change 0<d s;omega)
    subst p s
    have hdp : d (a++D::b) = d a+1 := by simp [d,List.count_cons,hb]
    have hdc : d (q++c)=d q := by simp [d,hc]
    have hn := hr a (q++c) ⟨b++r,by simp⟩ ⟨e,by simp⟩ (by omega)
    have h1 : u a ≤ u (a++D::b) := List.IsPrefix.count_le U (List.prefix_append _ _)
    have h2 : u q ≤ u (q++c) := List.IsPrefix.count_le U (List.prefix_append _ _)
    omega
  · intro hn
    unfold regular at hn
    push Not at hn
    obtain ⟨p,q,⟨r,rfl⟩,⟨s,rfl⟩,hd,hu⟩ := hn
    have he := cross_le (h:=h) (k:=k) (x:=p++[D]) (y:=q)
      (by simpa [u,D,U] using hu) (by simp [d] at hd ⊢;omega)
    obtain ⟨a,b,ha,hb,he⟩ := he
    exact ⟨a,b,ha.trans ⟨r,by simp⟩,hb.trans (List.prefix_append _ _),he⟩



def firstMeet (h k : ℕ) (x y p q : L) :=
  p <+: x ∧ q <+: y ∧ meet h k p q ∧
    ∀ r s, r <+: x → s <+: y → meet h k r s → p.length ≤ r.length

theorem first_exists (hc : cross h k x y) : ∃ p q, firstMeet h k x y p q := by
  let P (i : ℕ) := ∃ p q, p <+: x ∧ q <+: y ∧ meet h k p q ∧ p.length=i
  have hp : ∃ i, P i := by
    obtain ⟨p,q,ha,hb,he⟩ := hc
    exact ⟨_,p,q,ha,hb,he,rfl⟩
  obtain ⟨p,q,ha,hb,he,hn⟩ := Nat.find_spec hp
  exact ⟨p,q,ha,hb,he,fun r s hr hs h' => hn.le.trans
    (Nat.find_min' hp ⟨r,s,hr,hs,h',rfl⟩)⟩

theorem meet_len (hp : m p=0) (hq : m q=0) (he : meet h k p q) :
    h+p.length=k+1+q.length := by
  rw [len p,len q]
  unfold meet at he
  omega

theorem first_unique (hx : m x=0) (hy : m y=0)
    (hp : firstMeet h k x y p q) (hr : firstMeet h k x y r s) : p=r ∧ q=s := by
  have e := le_antisymm (hp.2.2.2 _ _ hr.1 hr.2.1 hr.2.2.1)
    (hr.2.2.2 _ _ hp.1 hp.2.1 hp.2.2.1)
  have hh {l t : L} (hl : l <+: t) (ht : m t=0) : m l=0 :=
    Nat.eq_zero_of_le_zero ((hl.count_le M).trans ht.le)
  have e₁ := meet_len (hh hp.1 hx) (hh hp.2.1 hy) hp.2.2.1
  have e₂ := meet_len (hh hr.1 hx) (hh hr.2.1 hy) hr.2.2.1
  exact ⟨(List.prefix_of_prefix_length_le hp.1 hr.1 e.le).eq_of_length e,
    (List.prefix_of_prefix_length_le hp.2.1 hr.2.1 (by omega)).eq_of_length (by omega)⟩

theorem first_swap (hp : m p=0) (hq : m q=0) (hr : m r=0) (hs : m s=0)
    (he : firstMeet h k (p++r) (q++s) p q) :
    firstMeet h k (p++s) (q++r) p q := by
  refine ⟨List.prefix_append _ _,List.prefix_append _ _,he.2.2.1,?_⟩
  intro a b ha hb h'
  have hma : m a=0 := Nat.eq_zero_of_le_zero
    ((ha.count_le M).trans (by simp [m] at hp hs ⊢;omega))
  have hmb : m b=0 := Nat.eq_zero_of_le_zero
    ((hb.count_le M).trans (by simp [m] at hq hr ⊢;omega))
  have e₁ := meet_len hp hq he.2.2.1
  have e₂ := meet_len hma hmb h'
  by_contra! ht
  have h₁ : a <+: p := List.prefix_of_prefix_length_le ha (List.prefix_append _ _) ht.le
  have h₂ : b <+: q := List.prefix_of_prefix_length_le hb (List.prefix_append _ _) (by omega)
  exact ht.not_ge (he.2.2.2 _ _ (h₁.trans he.1) (h₂.trans he.2.1) h')



abbrev Pair := L × L
abbrev wt (v : Pair) := v.1.length + v.2.length
def binary (v : Pair) := m v.1=0 ∧ m v.2=0
def dst (h k H K : ℕ) (v : Pair) :=
  h+u v.1=H+u v.2 ∧ k+d v.2=K+d v.1
def revDst (h k H K : ℕ) (v : Pair) :=
  h+u v.1+H=u v.2 ∧ k+1+d v.2+K+1=d v.1
def allowed (h k : ℕ) (v : Pair) := h≤u v.2 ∨ k≤d v.1

noncomputable def reflect (h k : ℕ) (v : Pair) : Pair :=
  if he : cross h k v.1 v.2 then
    let p := (first_exists he).choose
    let q := (first_exists he).choose_spec.choose
    (p++v.2.drop q.length,q++v.1.drop p.length)
  else v

theorem reflect_eq (hp : m p=0) (hq : m q=0) (hr : m r=0) (hs : m s=0)
    (he : firstMeet h k (p++r) (q++s) p q) :
    reflect h k (p++r,q++s) = (p++s,q++r) := by
  have hc : cross h k (p++r) (q++s) := ⟨p,q,he.1,he.2.1,he.2.2.1⟩
  unfold reflect
  rw [dif_pos hc]
  obtain ⟨h₁,h₂⟩ := first_unique (by simp [m] at hp hr ⊢;omega)
    (by simp [m] at hq hs ⊢;omega) (first_exists hc).choose_spec.choose_spec he
  dsimp only
  rw [h₂,h₁,List.drop_left,List.drop_left]

theorem reflect_spec {v : Pair} (hb : binary v) (hc : cross h k v.1 v.2) :
    let w := reflect h k v
    binary w ∧ cross h k w.1 w.2 ∧ reflect h k w = v ∧ wt w = wt v ∧
    (dst h k H K v ↔ revDst h k H K w) ∧ (revDst h k H K v ↔ dst h k H K w) := by
  rcases v with ⟨x,y⟩
  obtain ⟨p,q,he⟩ := first_exists hc
  change firstMeet h k x y p q at he
  obtain ⟨r,hx⟩ := he.1
  obtain ⟨s,hy⟩ := he.2.1
  subst x y
  simp only [binary,m,List.count_append] at hb
  have hp : m p=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) hb.1.le)
  have hr : m r=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) hb.1.le)
  have hq : m q=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) hb.2.le)
  have hs : m s=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) hb.2.le)
  have hh := first_swap hp hq hr hs he
  dsimp only
  rw [reflect_eq hp hq hr hs he]
  refine ⟨?_,⟨p,q,hh.1,hh.2.1,hh.2.2.1⟩,reflect_eq hp hq hs hr hh,?_,?_,?_⟩
  · simp [binary,m] at hp hq hr hs ⊢
    omega
  · simp [wt];omega
  · have hh' := he.2.2.1
    simp only [meet,dst,revDst,u,d,List.count_append] at hh' ⊢
    omega
  · have hh' := he.2.2.1
    simp only [meet,dst,revDst,u,d,List.count_append] at hh' ⊢
    omega



open scoped PowerSeries.WithPiTopology
open PowerSeries
noncomputable section
abbrev S := PowerSeries ℤ
variable {z₀ : S} {ι κ : Type}

theorem ts_reidx {P : ι → Prop} {Q : κ → Prop}
    {f : ι → S} {g : κ → S} (i : ι → κ)
    (hi : ∀ a, P a → Q (i a)) (hinj : ∀ a b, P a → P b → i a = i b → a=b)
    (hs : ∀ b, Q b → ∃ a, P a ∧ i a=b)
    (he : ∀ a, P a → f a = g (i a)) :
    (∑' a, if P a then f a else 0) = ∑' b, if Q b then g b else 0 := by
  symm
  have hp {a : ι} (ha : (if P a then f a else 0) ≠ 0) : P a := by
    by_contra hx
    simp [hx] at ha
  apply tsum_eq_tsum_of_ne_zero_bij (fun a => i a.val)
  · intro a b e
    exact Subtype.ext (hinj _ _ (hp a.property) (hp b.property) e)
  · intro b h
    change (if Q b then g b else 0) ≠ 0 at h
    split_ifs at h with hb
    · obtain ⟨a,ha,rfl⟩ := hs b hb
      exact ⟨⟨a,by change (if P a then f a else 0) ≠ 0;rw [if_pos ha,he _ ha];exact h⟩,rfl⟩
    · contradiction
  · intro a
    have ha := hp a.property
    rw [if_pos ha,if_pos (hi _ ha),he _ ha]

theorem fin_lists (N : ℕ) : Set.Finite {x : L | x.length ≤ N} := by
  let F (p : (i : Fin (N+1)) × Word i.val) := List.ofFn p.2
  apply (Set.finite_range F).subset
  intro x hx
  exact ⟨⟨⟨x.length,Nat.lt_succ_of_le hx⟩,x.get⟩,List.ofFn_get _⟩

theorem fin_pairs (N : ℕ) : Set.Finite {v : Pair | wt v ≤ N} := by
  apply ((fin_lists N).prod (fin_lists N)).subset
  rintro ⟨x,y⟩ h
  change x.length+y.length≤N at h
  exact ⟨show x.length≤N by omega,show y.length≤N by omega⟩

theorem sum_ord {F : ι → S} (h : ∀ n : ℕ, Set.Finite {i | ¬ (X:S)^(n+1) ∣ F i}) :
    Summable F := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro n
  refine summable_of_hasFiniteSupport ((h n).subset ?_)
  intro a ha he
  exact ha (X_pow_dvd_iff.mp he n (Nat.lt_succ_self _))

def GF (z : S) (P : Pair → Prop) :=
  ∑' v, if P v then z^(wt v) else 0

theorem sum_GF (hz : X ∣ z₀) (P : Pair → Prop) :
    Summable (fun v => if P v then z₀^(wt v) else 0) := by
  apply sum_ord
  intro n
  apply (fin_pairs n).subset
  intro v h
  by_contra hn
  apply h
  change ¬wt v ≤ n at hn
  split
  · exact (pow_dvd_pow_of_dvd hz _).trans (pow_dvd_pow _ (Nat.lt_of_not_ge hn))
  · exact dvd_zero _

theorem GF_split (hz : X ∣ z₀) (P Q : Pair → Prop) :
    GF z₀ P = GF z₀ (fun a => P a ∧ Q a) + GF z₀ (fun a => P a ∧ ¬ Q a) := by
  unfold GF
  rw [← (sum_GF hz _).tsum_add (sum_GF hz _)]
  apply tsum_congr
  intro v
  by_cases h : P v <;> by_cases h' : Q v <;> simp [h,h']



def WF (z : S) (h k : ℕ) := GF z (fun v => walk h k v.1 v.2)
def EF (z : S) (h k H K : ℕ) :=
  GF z (fun v => binary v ∧ dst h k H K v ∧ allowed h k v ∧ regular h k v.1 v.2)
def AF (z : S) (h k H K : ℕ) :=
  GF z (fun v => binary v ∧ dst h k H K v)
def BF (z : S) (h k H K : ℕ) :=
  GF z (fun v => binary v ∧ dst h k H K v ∧ ¬ allowed h k v)
def RF (z : S) (h k H K : ℕ) :=
  GF z (fun v => binary v ∧ revDst h k H K v)

theorem GF_eq {P Q : Pair → Prop} (e : ∀ a, P a ↔ Q a) :
    GF z₀ P = GF z₀ Q := by rw [show P=Q by exact funext (fun v => propext (e v))]

theorem reflection_eq (hz : X∣z₀) (h k H K : ℕ) :
    EF z₀ h k H K = AF z₀ h k H K - BF z₀ h k H K - RF z₀ h k H K := by
  let P (v : Pair) := binary v ∧ dst h k H K v ∧ allowed h k v
  let Q (v : Pair) := regular h k v.1 v.2
  have ha : AF z₀ h k H K = GF z₀ P + BF z₀ h k H K := by
    unfold AF
    rw [GF_split hz _ (allowed h k)]
    apply congrArg₂ (·+·)
    · apply GF_eq;intros;unfold P;tauto
    · apply GF_eq;intros;tauto
  have hb : EF z₀ h k H K = GF z₀ (fun v => P v ∧ Q v) := by
    apply GF_eq;intros;unfold P Q;tauto
  have hc (v : Pair) : P v ∧ ¬ Q v ↔ binary v ∧ dst h k H K v ∧ cross h k v.1 v.2 := by
    constructor
    · rintro ⟨⟨h₁,h₂,_⟩,h₃⟩
      exact ⟨h₁,h₂,(cross_iff (by have := h₂.2;omega)).mpr h₃⟩
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨⟨h₁,h₂,?_⟩,(cross_iff (by have := h₂.2;omega)).mp h₃⟩
      obtain ⟨p,q,_,hq,hu,_⟩ := h₃
      exact Or.inl ((Nat.le_add_right _ _).trans (hu.le.trans (hq.count_le U)))
  have hd (v : Pair) (hr : revDst h k H K v) : cross h k v.1 v.2 := by
    obtain ⟨hu,hd⟩ := hr
    exact cross_le (by omega) (by omega)
  have he : GF z₀ (fun v => P v ∧ ¬ Q v) = RF z₀ h k H K := by
    rw [GF_eq hc]
    unfold RF GF
    apply ts_reidx (reflect h k)
    · rintro v ⟨hb,he,hc⟩
      obtain ⟨h₁,_,_,_,hh,_⟩ := reflect_spec (H:=H) (K:=K) hb hc
      exact ⟨h₁,hh.mp he⟩
    · rintro v w ⟨hv,_,hvc⟩ ⟨hw,_,hwc⟩ e
      have h₁ := (reflect_spec (H:=H) (K:=K) hv hvc).2.2.1
      have h₂ := (reflect_spec (H:=H) (K:=K) hw hwc).2.2.1
      rwa [e,h₂,eq_comm] at h₁
    · rintro v ⟨hv,he⟩
      obtain ⟨h₁,h₂,h₃,_,_,hh⟩ := reflect_spec (H:=H) (K:=K) hv (hd _ he)
      exact ⟨_,⟨h₁,hh.mp he,h₂⟩,h₃⟩
    · rintro v ⟨hv,_,hc⟩
      rw [(reflect_spec (H:=H) (K:=K) hv hc).2.2.2.1]
  rw [ha,add_sub_cancel_right,GF_split hz P Q,←hb,he,add_sub_cancel_right]


theorem has_reidx {P : ι → Prop} {Q : κ → Prop}
    {f : ι → S} {g : κ → S} (i : ι → κ)
    (hi : ∀ a, P a → Q (i a)) (hinj : ∀ a b, P a → P b → i a = i b → a=b)
    (hs : ∀ b, Q b → ∃ a, P a ∧ i a=b)
    (he : ∀ a, P a → f a = g (i a)) :
    HasSum (fun b => if Q b then g b else 0) z₀ ↔ HasSum (fun a => if P a then f a else 0) z₀ := by
  have hp {a : ι} (ha : (if P a then f a else 0) ≠ 0) : P a := by
    by_contra hx
    simp [hx] at ha
  apply hasSum_iff_hasSum_of_ne_zero_bij (fun a => i a.val)
  · intro a b e
    exact Subtype.ext (hinj _ _ (hp a.property) (hp b.property) e)
  · intro b h
    change (if Q b then g b else 0) ≠ 0 at h
    split_ifs at h with hb
    · obtain ⟨a,ha,rfl⟩ := hs b hb
      exact ⟨⟨a,by change (if P a then f a else 0) ≠ 0;rw [if_pos ha,he _ ha];exact h⟩,rfl⟩
    · contradiction
  · intro a
    have ha := hp a.property
    rw [if_pos ha,if_pos (hi _ ha),he _ ha]


theorem mul_ts (a : S) {f : ι → S} (hf : Summable f) :
    a*(∑' i, f i) = ∑' i, a*f i := (hf.hasSum.mul_left a).tsum_eq.symm
theorem ts_mul (a : S) {f : ι → S} (hf : Summable f) :
    (∑' i, f i)*a = ∑' i, f i*a := (hf.hasSum.mul_right a).tsum_eq.symm

theorem box_sum {f : ι × κ → S} {g : ι → S} (hf : HasSum f z₀)
    (h : ∀ i, (∑' j, f (i,j)) = g i) : HasSum g z₀ := by
  apply hf.prod_fiberwise
  intro i
  rw [←h]
  exact (hf.summable.prod_factor _).hasSum

theorem cut_unique {x y : L} (hp : m p=0) (hq : m q=0) (he : cut p x=cut q y) :
    p=q ∧ x=y := by
  have ha : p <+: cut p x := List.prefix_append _ _
  have hb : q <+: cut p x := he.symm ▸ (List.prefix_append _ _ : q <+: cut q y)
  have hn : p.length=q.length := by
    by_contra h
    rcases List.append_eq_append_iff.mp he with ⟨l,rfl,hl⟩|⟨l,rfl,hl⟩ <;>
      cases l with
      | nil => simp at h
      | cons b l =>
        simp at hl
        simp only [m,List.count_append,List.count_cons] at hp hq
        have he : b = M := by first | exact hl.1 | exact hl.1.symm
        subst b
        simp at hp hq
  obtain ⟨h1,h2⟩ := List.append_inj he hn
  exact ⟨h1,(List.cons.inj h2).2⟩



abbrev Idx := ℕ × ℕ
def leg (h k : ℕ) (v : Idx) (a : Pair) :=
  binary a ∧ dst h k (v.1+1) (v.2+1) a ∧ allowed h k a ∧ regular h k a.1 a.2
def jump (v : Idx) (b : Pair) := walk (v.1+1) (v.2+1) b.1 b.2
def flight (h k : ℕ) (a : Idx × Pair × Pair) :=
  leg h k a.1 a.2.1 ∧ jump a.1 a.2.2
def land (a : Idx × Pair × Pair) : Pair :=
  (cut a.2.1.1 a.2.2.1,cut a.2.1.2 a.2.2.2)
def marked (h k : ℕ) (v : Pair) := walk h k v.1 v.2 ∧ ¬ m v.1=0

theorem land_marked (v) (hv : flight h k v) : marked h k (land v) := by
  rcases v with ⟨⟨a,b⟩,⟨p,q⟩,x,y⟩
  rcases hv with ⟨⟨⟨hp,hq⟩,⟨hU,hD⟩,ha,hr⟩,hw⟩
  exact ⟨(walk_cut hp hq hU hD).mpr ⟨by simp,by simp,ha,hr,hw⟩,
    by simp [land,cm]⟩

theorem land_inj (v w) (hv : flight h k v) (hw : flight h k w) (he : land v=land w) :
    v=w := by
  rcases v with ⟨⟨a,b⟩,⟨p,q⟩,x,y⟩
  rcases w with ⟨⟨c,f⟩,⟨r,s⟩,z,t⟩
  obtain ⟨rfl,rfl⟩ := cut_unique hv.1.1.1 hw.1.1.1 (congrArg Prod.fst he)
  obtain ⟨rfl,rfl⟩ := cut_unique hv.1.1.2 hw.1.1.2 (congrArg Prod.snd he)
  have he₁ := hv.1.2.1
  have he₂ := hw.1.2.1
  simp only [dst] at he₁ he₂
  congr 2 <;> omega

theorem land_surj (v) (hv : marked h k v) : ∃ w, flight h k w ∧ land w = v := by
  rcases v with ⟨v,w⟩
  change walk h k v w ∧ ¬ m v=0 at hv
  have hm := hv.1.2.2.1
  obtain ⟨p,x,rfl,hp⟩ := split_first (a:=M) (x:=v) (Nat.pos_of_ne_zero hv.2)
  obtain ⟨q,y,rfl,hq⟩ := split_first (a:=M) (x:=w) (show 0 < m w by have := hv.2;omega)
  change m p=0 at hp
  change m q=0 at hq
  obtain ⟨hu,hd,_⟩ := hv.1.2.2.2.2.1 p q ((mark_cut hp hq).mpr (.inl ⟨rfl,rfl⟩))
  obtain ⟨a,ha⟩ : ∃ a, h+u p=a+1+u q := ⟨h+u p-u q-1,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, k+d q=b+1+d p := ⟨k+d q-d p-1,by omega⟩
  obtain ⟨_,_,he,hr,hw⟩ := (walk_cut hp hq ha hb).mp hv.1
  exact ⟨((a,b),(p,q),(x,y)),⟨⟨⟨hp,hq⟩,⟨ha,hb⟩,he,hr⟩,hw⟩,rfl⟩



theorem transfer_sum (hz : X∣z₀) (h k : ℕ) :
    HasSum (fun v : Idx => z₀^2 * EF z₀ h k (v.1+1) (v.2+1) *
      WF z₀ (v.1+1) (v.2+1)) (GF z₀ (marked h k)) := by
  have hs : HasSum (fun v => if marked h k v then z₀^(wt v) else 0)
      (GF z₀ (marked h k)) := (sum_GF hz _).hasSum
  have hb := (has_reidx (P:=flight h k) (Q:=marked h k) (f:=fun v => z₀^(wt (land v)))
    (g:=fun v => z₀^(wt v)) land land_marked land_inj land_surj (fun _ _ => rfl)).mp hs
  apply box_sum hb
  intro v
  let A (a : Pair) := if leg h k v a then z₀^(wt a) else 0
  let B (b : Pair) := if jump v b then z₀^(wt b) else 0
  change _ = z₀^2*(∑' a,A a)*(∑' b,B b)
  have hA : Summable A := sum_GF hz (leg h k v)
  have hB : Summable B := sum_GF hz (jump v)
  rw [(hb.summable.prod_factor v).tsum_prod,mul_ts _ hA,ts_mul _ (hA.mul_left _)]
  apply tsum_congr
  intro a
  rw [mul_ts _ hB]
  apply tsum_congr
  intro b
  have he : wt (land (v,a,b)) = 2+wt a+wt b := by simp [land,cut,wt];omega
  by_cases ha : leg h k v a <;> by_cases hb' : jump v b <;>
    simp [flight,A,B,ha,hb',he,pow_add]

theorem terminal (h k : ℕ) (v : Pair) :
    (walk h k v.1 v.2 ∧ m v.1=0) ↔
      (binary v ∧ dst h k 0 0 v ∧ allowed h k v ∧ regular h k v.1 v.2) := by
  rcases v with ⟨x,y⟩
  simp only [binary,dst,allowed,walk,zero_add]
  constructor
  · rintro ⟨⟨hu,hd,hm,hr,_⟩,he⟩
    exact ⟨⟨he,hm.symm.trans he⟩,⟨hu,hd⟩,Or.inl (by omega),hr⟩
  · rintro ⟨⟨hx,hy⟩,⟨hu,hd⟩,_,hr⟩
    have hole (p q) (h : mark x y p q) : False :=
      (show m p < m x from h.1.lt).not_ge (by omega)
    exact ⟨⟨hu,hd,hx.trans hy.symm,hr,fun _ _ ha => (hole _ _ ha).elim,
      fun _ _ _ _ ha => (hole _ _ ha).elim⟩,hx⟩

theorem transfer (hz : X∣z₀) (h k : ℕ) :
    WF z₀ h k = EF z₀ h k 0 0 +
    ∑' v : Idx, z₀^2 * EF z₀ h k (v.1+1) (v.2+1) * WF z₀ (v.1+1) (v.2+1) := by
  unfold WF
  rw [GF_split hz _ (fun v => m v.1=0),GF_eq (terminal h k)]
  exact congrArg (EF z₀ h k 0 0 + ·) (transfer_sum hz h k).tsum_eq.symm



abbrev WP := (n : ℕ) × Word n × Word n
def flat (b : WP) : Pair := (List.ofFn b.2.1,List.ofFn b.2.2)
def legal (b : WP) := valid b.2.1 b.2.2
theorem flat_inj : Function.Injective flat := by
  rintro ⟨n,w,z⟩ ⟨m,x,y⟩ e
  obtain ⟨hw,hz⟩ := Prod.mk.inj e
  have h : n=m := by simpa using congrArg List.length hw
  subst m
  have hw' := List.ofFn_injective hw
  have hz' := List.ofFn_injective hz
  simp only at hw' hz'
  subst x y
  rfl

theorem flat_surj (v : Pair) (hv : walk 0 0 v.1 v.2) : ∃ b, legal b ∧ flat b=v := by
  rcases v with ⟨x,y⟩
  have h : x.length=y.length := by
    rw [len x,len y]
    obtain ⟨hu,hd,hm,_⟩ := hv
    simp only [zero_add] at hu hd
    rw [hu,hd,hm]
  have e : ∃ w : Word x.length, List.ofFn w = y := by
    rw [h]
    exact ⟨_,List.ofFn_get y⟩
  obtain ⟨w,hw⟩ := e
  refine ⟨⟨x.length,x.get,w⟩, (valid_walk x.get w).mpr ?_, ?_⟩
  · rw [List.ofFn_get,hw]
    exact hv
  · simp [flat,hw]

theorem walk_sum (hz : X∣z₀) :
    HasSum (fun j => (OMA.S_oeis_a053617.a j:S) * (z₀^2)^j) (WF z₀ 0 0) := by
  let P (v : Pair) := walk 0 0 v.1 v.2
  have he := (has_reidx (P:=legal) (Q:=P) (z₀:=WF z₀ 0 0)
    (f:=fun b => (z₀^2)^b.1) (g:=fun v => z₀^(wt v)) flat
    (fun b h => (valid_walk _ _).mp h)
    (fun _ _ _ _ h => flat_inj h) flat_surj
    (fun b _ => by simp [flat,wt,← pow_mul,two_mul])).mp (sum_GF hz P).hasSum
  apply he.sigma
  intro j
  have hn := hasSum_fintype (fun v : Word j × Word j =>
    if legal ⟨j,v⟩ then (z₀^2)^j else 0)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hn
  rw [count_paths]
  exact hn


/- Formal generating series for constrained pairs of paths. -/


theorem GF_null {P : Pair → Prop} (hp : ∀ v, ¬ P v) : GF z₀ P = 0 := by
  simp [GF,hp]

theorem GF_sw (z : S) (P : Pair → Prop) :
    GF z (fun v => P v.swap) = GF z P := by
  unfold GF
  apply ts_reidx Prod.swap (fun _ h => h) (fun _ _ _ _ e => Prod.swap_injective e)
    (fun v h => ⟨v.swap,h,rfl⟩)
  simp [wt,add_comm]

def prepend (a : Hue) (v : Pair) : Pair := (a::v.1,v.2)

theorem GF_pre (hz : X∣z₀) (P : Pair → Prop) (a : Hue) :
    GF z₀ (fun v => P v ∧ v.1.head?=some a) = z₀*GF z₀ (fun v => P (prepend a v)) := by
  unfold GF
  rw [mul_ts _ (sum_GF hz _)]
  symm
  simp only [mul_ite,mul_zero]
  apply ts_reidx (prepend a)
  · exact fun v h => ⟨h,rfl⟩
  · rintro ⟨u,v⟩ ⟨p,q⟩ _ _ e
    simpa [prepend] using e
  · rintro ⟨x,y⟩ ⟨h,hx⟩
    cases x with
    | nil => cases hx
    | cons b l =>
      have e : b=a := Option.some.inj hx
      subst b
      exact ⟨(l,y),h,rfl⟩
  · intro v hv
    simp [wt,prepend,show v.1.length+1+v.2.length=1+(v.1.length+v.2.length) by omega,pow_add]

theorem GF_head (hz : X∣z₀) {P : Pair → Prop} (hp : ∀ v, P v → binary v) :
    GF z₀ P = GF z₀ (fun v => P v ∧ v.1=[]) +
    z₀*(GF z₀ (fun v => P (prepend U v)) + GF z₀ (fun v => P (prepend D v))) := by
  rw [mul_add,← GF_pre hz P U,← GF_pre hz P D, GF_split hz P (fun v => v.1=[])]
  congr 1
  rw [GF_split hz _ (fun v => v.1.head?=some U)]
  apply congrArg₂ (·+·)
  · apply GF_eq
    rintro ⟨x,y⟩
    cases x <;> simp
  · apply GF_eq
    rintro ⟨x,y⟩
    cases x with
    | nil => simp
    | cons b l =>
      by_cases hv : P (b::l,y)
      · have hb := (hp _ hv).1
        rcases hue_cases b with rfl|rfl|rfl <;> simp [hv,U,D,M,m,List.count_cons] at hb ⊢
      · simp [hv]

theorem GF_second (hz : X∣z₀) {P : Pair → Prop} (hp : ∀ v, P v → binary v) :
    GF z₀ P = GF z₀ (fun v => P v ∧ v.2=[]) +
    z₀*(GF z₀ (fun v => P (v.1,U::v.2)) + GF z₀ (fun v => P (v.1,D::v.2))) := by
  have hh := GF_head hz (P:=fun v => P v.swap) (fun v hv => And.symm (hp _ hv))
  rw [← GF_sw z₀ P,← GF_sw z₀ (fun x => P x ∧ x.2=[]),
    ← GF_sw z₀ (fun x => P (x.1,U::x.2)),← GF_sw z₀ (fun x => P (x.1,D::x.2))]
  exact hh



def UF (z : S) (h k H K : ℕ) := GF z (fun v => (binary v ∧ dst h k H K v) ∧ v.1=[])

theorem AF_step (hz : X∣z₀) (h k H K : ℕ) :
    AF z₀ h k H K = UF z₀ h k H K + z₀*(AF z₀ (h+1) k H K + AF z₀ h k H (K+1)) := by
  unfold AF
  rw [GF_head hz (hp:=fun _ h => h.1)]
  unfold UF
  congr 2
  apply congrArg₂ (·+·) <;> apply GF_eq <;> rintro ⟨x,y⟩ <;>
    simp [prepend,binary,dst,u,d,m,List.count_cons,U,D,M] <;> omega

theorem AF_swap (z : S) (h k H K : ℕ) : AF z h k H K = AF z H K h k := by
  unfold AF
  rw [← GF_sw z (fun v => binary v ∧ dst h k H K v)]
  apply GF_eq
  intro v
  simp only [binary,dst,Prod.fst_swap,Prod.snd_swap]
  tauto

theorem UF_zero (z : S) (ht : h < H ∨ K < k) : UF z h k H K = 0 := by
  apply GF_null
  rintro ⟨x,y⟩ ⟨⟨_,hu,hd⟩,he⟩
  change x=[] at he
  subst x
  simp [u,d] at hu hd
  omega

theorem AF_base_step (hz : X∣z₀) (h k : ℕ) :
    AF z₀ h (k+1) 0 0 = z₀*(AF z₀ (h+1) (k+1) 0 0 + AF z₀ h k 0 0) := by
  rw [AF_step hz h (k+1),UF_zero _ (.inr (by omega)),zero_add]
  congr 2
  apply GF_eq;intro v;simp [dst];omega

theorem AF_side_step (hz : X∣z₀) (h : ℕ) :
    AF z₀ (h+1) 0 0 0 = z₀*(AF z₀ h 0 0 0 + AF z₀ (h+1) 1 0 0) := by
  rw [AF_swap z₀ (h+1) 0, AF_step hz 0,UF_zero _ (.inl (by omega)),zero_add,
    AF_swap z₀ 1 0, AF_swap z₀ 0 0]
  congr 2
  apply GF_eq;intro v;simp [dst];omega



def prev (f : ℕ → S) : ℕ → S
  | 0 => 0
  | i+1 => f i

def δ (h k H K : ℕ) : S := if h=H ∧ k=K then 1 else 0

theorem UF_step (hz : X∣z₀) (h k H K : ℕ) :
    UF z₀ h k H K = δ h k H K + z₀ * (prev (fun i => UF z₀ i k H K) h +
      prev (fun j => UF z₀ h k H j) K) := by
  unfold UF
  rw [GF_second hz (hp:=fun _ h => h.1.1)]
  apply congrArg₂ (·+·)
  · unfold GF
    rw [tsum_eq_single ([],[])]
    · simp [wt,binary,dst,u,d,m,δ]
    · rintro ⟨x,y⟩ h
      split_ifs with hx
      · exact (h (Prod.ext hx.1.2 hx.2)).elim
      · rfl
  · apply congrArg
    apply congrArg₂ (·+·)
    · cases h with
      | zero =>
        rw [prev]
        apply GF_null
        rintro ⟨x,y⟩ ⟨⟨_,hu,_⟩,he⟩
        change x=[] at he;subst x
        simp [u,List.count_cons] at hu
      | succ h =>
        rw [prev]
        apply GF_eq
        rintro ⟨x,y⟩
        simp [binary,dst,u,d,m,U,D,M,List.count_cons]
        omega
    · cases K with
      | zero =>
        rw [prev]
        apply GF_null
        rintro ⟨x,y⟩ ⟨⟨_,_,hd⟩,he⟩
        change x=[] at he;subst x
        simp [d,List.count_cons] at hd
      | succ K =>
        rw [prev]
        apply GF_eq
        rintro ⟨x,y⟩
        simp [binary,dst,u,d,m,U,D,M,List.count_cons]
        omega

theorem BF_step (hz : X∣z₀) (h k H K : ℕ) :
    BF z₀ (h+1) (k+1) (H+1) (K+1) = UF z₀ h k H K + z₀ *
      (prev (fun i => BF z₀ (h+1) (k+1) (i+1) (K+1)) H +
       prev (fun j => BF z₀ (h+1) (j+1) (H+1) (K+1)) k) := by
  unfold BF
  rw [GF_head hz (hp:=fun _ h => h.1)]
  apply congrArg₂ (·+·)
  · apply GF_eq
    rintro ⟨x,y⟩
    simp [dst,allowed,d,u]
    by_cases hx : x=[]
    · subst x;simp;omega
    · simp [hx]
  · apply congrArg
    apply congrArg₂ (·+·)
    · cases H with
      | zero =>
        rw [prev]
        apply GF_null
        rintro ⟨x,y⟩ ⟨_,⟨hu,_⟩,hn⟩
        simp [prepend,u,allowed,List.count_cons] at hu hn
        omega
      | succ H =>
        rw [prev]
        apply GF_eq
        rintro ⟨x,y⟩
        simp [prepend,binary,dst,allowed,u,d,m,U,D,M,List.count_cons]
        omega
    · cases k with
      | zero =>
        rw [prev]
        apply GF_null
        rintro ⟨x,y⟩ ⟨_,_,hn⟩
        simp [prepend,d,allowed,List.count_cons] at hn
      | succ k =>
        rw [prev]
        apply GF_eq
        rintro ⟨x,y⟩
        simp [prepend,binary,dst,allowed,u,d,m,U,D,M,List.count_cons]
        omega



theorem AF_root_step (hz : X∣z₀) :
    AF z₀ 0 0 0 0 = 1+z₀*(AF z₀ 1 0 0 0 + AF z₀ 0 1 0 0) := by
  rw [AF_step hz,UF_step hz,AF_swap z₀ 0 0 0 1]
  simp [δ,prev]

theorem by_powers {a b : S} (h : ∀ n : ℕ, (X:S)^n ∣ a-b) : a=b := by
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _),map_zero]

theorem gain {a b c d : S} (hz : X∣z₀) (ha : (X:S)^n ∣ a-c) (hb : (X:S)^n ∣ b-d) :
    (X:S)^(n+1) ∣ z₀*(a+b) - z₀*(c+d) := by
  rw [←mul_sub,show a+b-(c+d)=a-c+(b-d) by ring,pow_succ']
  exact mul_dvd_mul hz (dvd_add ha hb)

variable {t c₀ : S}
theorem AF_base (hz : X∣z₀) (ht : t=z₀*(1+t^2)) (hc : c₀=1+z₀*(c₀*t+c₀*t)) (h k : ℕ) :
    AF z₀ h k 0 0 = c₀*t^(h+k) := by
  apply by_powers
  intro n
  induction n generalizing h k with
  | zero => simp
  | succ n ih =>
    cases k with
    | succ k =>
      rw [AF_base_step hz]
      have e : c₀*t^(h+(k+1)) = z₀*(c₀*t^(h+1+(k+1)) + c₀*t^(h+k)) := by
        rw [show h+1+(k+1)=h+k+2 by omega,show h+(k+1)=h+k+1 by omega,pow_succ,pow_add t (h+k) 2]
        linear_combination c₀*t^(h+k) * ht
      rw [e]
      exact gain hz (ih _ _) (ih _ _)
    | zero =>
      cases h with
      | zero =>
        rw [AF_root_step hz]
        simpa [← hc] using (show (X:S)^(n+1) ∣
          (1+z₀*(AF z₀ 1 0 0 0 + AF z₀ 0 1 0 0)) - (1+z₀*(c₀*t+c₀*t)) from by
            rw [add_sub_add_left_eq_sub]
            exact gain hz (by simpa using ih 1 0) (by simpa using ih 0 1))
      | succ h =>
        rw [AF_side_step hz]
        have e : c₀*t^(h+1+0) = z₀*(c₀*t^(h+0)+c₀*t^(h+1+1)) := by
          rw [Nat.add_zero,Nat.add_zero,pow_succ t (h+1),pow_succ]
          linear_combination c₀*t^h * ht
        rw [e]
        exact gain hz (ih _ _) (ih _ _)



theorem RF_base (hz : X∣z₀) (ht : t=z₀*(1+t^2)) (hc : c₀=1+z₀*(c₀*t+c₀*t))
    (h k H K : ℕ) : RF z₀ h k H K = c₀*t^(h+k+H+K+2) := by
  rw [show h+k+H+K+2=h+H+(k+K+2) by omega,← AF_base hz ht hc]
  apply GF_eq
  intro v
  apply and_congr_right'
  unfold revDst dst
  omega

theorem BF_base (z₀ : S) (h k H K : ℕ) (hh : h=0 ∨ H=0) : BF z₀ h k H K = 0 := by
  apply GF_null
  intro v hv
  have := hv.2.1.1
  exact hv.2.2 (.inl (by omega))

theorem EF_boundary (hz : X∣z₀) (ht : t=z₀*(1+t^2)) (hc : c₀=1+z₀*(c₀*t+c₀*t))
    (h k H K : ℕ) (he : (h=0 ∧ k=0) ∨ (H=0 ∧ K=0)) :
    EF z₀ h k H K = c₀*(1-t^2)*t^(h+k+H+K) := by
  rw [reflection_eq hz,RF_base hz ht hc,BF_base _ _ _ _ _ (by tauto),sub_zero]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [AF_swap,AF_base hz ht hc];simp only [zero_add];ring
  · rw [AF_base hz ht hc];simp only [Nat.add_zero];ring

def T : S := X
def Z : S := T*invOfUnit (1+T^2) 1
def G : S := (1+T^2)*invOfUnit (1-T^2) 1
theorem tdiv : X∣T := dvd_refl _
theorem zdiv : X∣Z := dvd_mul_of_dvd_left tdiv _
theorem Tg : T=Z*(1+T^2) := by
  unfold Z
  rw [mul_assoc,mul_comm (invOfUnit _ _),mul_invOfUnit (1+T^2) 1 (by simp [T]),mul_one]
theorem Gq : G*(1-T^2)=1+T^2 := by
  unfold G
  rw [mul_assoc,mul_comm (invOfUnit _ _),mul_invOfUnit (1-T^2) 1 (by simp [T]),mul_one]
theorem Gg : G=1+Z*(G*T+G*T) := by
  linear_combination (1-Z*T)*Gq + (G+1)*T*Tg



/- A change of basis preserving the unilateral shift relations. -/
def Q : ℕ → ℕ → S
  | 0, j => T^j
  | i+1, 0 => T^(i+1)
  | i+1, j+1 => T*(Q i (j+1)+Q (i+1) j)-Q i j

theorem Q_symm (i j : ℕ) : Q i j=Q j i := by
  induction i generalizing j with
  | zero => cases j <;> simp [Q]
  | succ i ih =>
    induction j with
    | zero => simp [Q]
    | succ j jh => rw [Q.eq_3,Q.eq_3, ih (j+1),ih j,jh,add_comm]

theorem Q_bound (i j n : ℕ) (h : n+i ≤ j) : (X:S)^n ∣ Q i j := by
  induction i generalizing j n with
  | zero => rw [Q]; exact pow_dvd_pow _ (by omega)
  | succ i ih =>
    induction j generalizing n with
    | zero => omega
    | succ j jh =>
      cases n with
      | zero => simp
      | succ n =>
        rw [Q]
        apply dvd_sub
        · rw [pow_succ']
          exact mul_dvd_mul tdiv (dvd_add (ih _ _ (by omega)) (jh _ (by omega)))
        · exact ih _ _ (by omega)

def decay (f : ι → S) := ∀ n : ℕ, Set.Finite {i | ¬ (X:S)^(n+1) ∣ f i}
theorem Q_decay (i : ℕ) : decay (Q i) := by
  intro n
  apply (Set.finite_Iic (n+i)).subset
  intro j hj
  by_contra he
  exact hj (Q_bound _ _ _ (by simp at he;omega))

theorem decay.prod {a : ι → S} {b : κ → S} (ha : decay a) (hb : decay b) :
    decay (fun p : ι × κ => a p.1 * b p.2) := by
  intro n
  apply ((ha n).prod (hb n)).subset
  rintro ⟨i,j⟩ h
  exact ⟨fun he => h (dvd_mul_of_dvd_left he _),fun he => h (dvd_mul_of_dvd_right he _)⟩

theorem decay.smul {a : ι → S} (ha : decay a) (b : ι → S) :
    decay (fun i => a i*b i) := by
  intro n
  apply (ha n).subset
  intro i h he
  exact h (dvd_mul_of_dvd_left he _)

theorem decay.sum {a : ι → S} (ha : decay a) : Summable a := sum_ord ha

def tr1 (f : ℕ → S) (i : ℕ) := ∑' j, Q i j * f j
theorem sum_tr1 (f : ℕ → S) (i : ℕ) : Summable (fun j => Q i j*f j) :=
  ((Q_decay i).smul f).sum

theorem tr1_add (f g : ℕ → S) (i : ℕ) :
    tr1 (fun j => f j+g j) i = tr1 f i + tr1 g i := by
  simp only [tr1,mul_add,(sum_tr1 _ _).tsum_add (sum_tr1 _ _)]

theorem tr1_left (c : S) (f : ℕ → S) (i : ℕ) :
    tr1 (fun j => c*f j) i = c * tr1 f i := by
  unfold tr1
  rw [mul_ts c (sum_tr1 _ _)]
  exact tsum_congr (fun j => mul_left_comm _ _ _)

theorem tr1_right (c : S) (f : ℕ → S) (i : ℕ) :
    tr1 (fun j => f j*c) i = tr1 f i * c := by
  unfold tr1
  rw [ts_mul c (sum_tr1 _ _)]
  exact tsum_congr (fun j => (mul_assoc _ _ _).symm)



def nex (f : ℕ → S) (i : ℕ) := f (i+1)
theorem tr1_pre_sum (f : ℕ → S) (i : ℕ) :
    HasSum (fun j => Q i (j+1)*f j) (tr1 (prev f) i) := by
  have hh := (sum_tr1 (prev f) i).comp_injective
    (i:=fun j => j+1) (fun a b e => Nat.succ.inj e)
  apply hh.hasSum_iff.mpr
  rw [tr1,(sum_tr1 _ _).tsum_eq_zero_add]
  simp [prev,Function.comp_def]

theorem tr1_prev (f : ℕ → S) (i : ℕ) : tr1 (prev f) i =
    T*tr1 f i - prev (tr1 f) i + T*prev (tr1 (prev f)) i := by
  have hh := (tr1_pre_sum f i).tsum_eq
  cases i with
  | zero =>
    rw [←hh,prev,prev,mul_zero,sub_zero,add_zero,tr1,mul_ts _ (sum_tr1 _ _)]
    apply tsum_congr
    intro j
    rw [Q,Q,pow_succ',mul_assoc]
  | succ i =>
    rw [prev,prev,←hh,←(tr1_pre_sum f i).tsum_eq,tr1,tr1]
    rw [mul_ts _ (sum_tr1 _ _),mul_ts _ (tr1_pre_sum _ _).summable,
      ← ((sum_tr1 f _).mul_left T).tsum_sub (sum_tr1 f _),
      ← (((sum_tr1 f _).mul_left T).sub (sum_tr1 f _)).tsum_add
        ((tr1_pre_sum f _).summable.mul_left T)]
    apply tsum_congr
    intro j
    rw [Q.eq_3]
    ring

theorem tr1_prev_nex (f : ℕ → S) (i : ℕ) :
    tr1 f i = Q i 0*f 0 + tr1 (prev (nex f)) i := by
  rw [←(tr1_pre_sum (nex f) i).tsum_eq,tr1,(sum_tr1 _ _).tsum_eq_zero_add]
  rfl

theorem tr1_nex (f : ℕ → S) (i : ℕ) : tr1 (nex f) i =
    T*tr1 f i - nex (tr1 f) i + T*nex (tr1 (nex f)) i := by
  have hh := tr1_prev (nex f) (i+1)
  have he : Q (i+1) 0 = T*Q i 0 := by
    rw [Q_symm (i+1) 0,Q_symm i 0,Q,Q,pow_succ']
  rw [nex,nex,tr1_prev_nex f i,tr1_prev_nex f (i+1),he,hh,prev,prev]
  ring

theorem tr1_comm (f : ℕ → ℕ → S) (i j : ℕ) :
    tr1 (fun a => tr1 (f a) j) i = tr1 (fun b => tr1 (fun a => f a b) i) j := by
  have hs := ((Q_decay i).prod (Q_decay j)).smul (fun ab => f ab.1 ab.2)
  unfold tr1
  simp_rw [mul_ts _ (sum_tr1 _ _)]
  have h := Summable.tsum_comm (f:=fun a b => Q i a*Q j b*f a b) hs.sum
  simpa only [mul_assoc,mul_left_comm] using h.symm



theorem tr1_sub (f g : ℕ → S) (i : ℕ) :
    tr1 (fun j => f j-g j) i = tr1 f i - tr1 g i := by
  simp only [tr1,mul_sub,(sum_tr1 _ _).tsum_sub (sum_tr1 _ _)]

theorem t2nz : (1-T^2) ≠ (0:S) := by
  intro h
  have hh := congrArg constantCoeff h
  simp [T] at hh

theorem tr1_twice_prev (f : ℕ → S) (i : ℕ) :
    tr1 (tr1 (prev f)) i = prev (tr1 (tr1 f)) i := by
  have h₁ := tr1_prev (tr1 f) i
  have h₂ := tr1_prev (tr1 (prev f)) i
  have h (k : ℕ) := congrArg (fun v => tr1 v k)
    (show tr1 (prev f) = fun j => T*tr1 f j - prev (tr1 f) j + T*prev (tr1 (prev f)) j
      from funext (tr1_prev f))
  simp only [tr1_add,tr1_sub,tr1_left] at h
  apply mul_left_cancel₀ t2nz
  cases i with
  | zero => simp only [prev] at h₁ h₂ ⊢;linear_combination h 0 - h₁ + T*h₂
  | succ i => simp only [prev] at h₁ h₂ ⊢;linear_combination h (i+1) - h₁ + T*h₂ - T*(h i)

def R : S := invOfUnit (1-T^2) 1
theorem Rq : R*(1-T^2)=1 := invOfUnit_mul _ _ (by simp [T])

def geo (i : ℕ) := T^i
theorem tr1_geo (i : ℕ) : tr1 geo i = (if i=0 then R else 0) := by
  have h : nex geo = fun j => T*geo j := by funext j; exact pow_succ' _ _
  cases i with
  | zero =>
    have hh := tr1_prev_nex geo 0
    rw [tr1_prev,h,tr1_left,prev,prev,Q] at hh
    unfold geo at hh ⊢
    rw [if_pos rfl]
    apply mul_right_cancel₀ t2nz
    rw [Rq]
    linear_combination hh
  | succ i =>
    have hh := tr1_nex geo i
    rw [h,nex,nex,tr1_left,tr1_left] at hh
    rw [if_neg (Nat.succ_ne_zero _)]
    apply mul_left_cancel₀ t2nz
    linear_combination hh

def basis (i j : ℕ) : S := if i=j then 1 else 0
theorem tr1_basis (i : ℕ) : tr1 (basis i) = Q i := by
  funext j
  rw [tr1,tsum_eq_single i (fun k hk => by simp [basis,Ne.symm hk])]
  simp [basis,Q_symm j i]

theorem tr1_Q (i j : ℕ) : tr1 (Q i) j = R*basis i j := by
  induction i generalizing j with
  | zero =>
    have hh : Q 0=geo := by funext k;rw [Q];rfl
    rw [hh,tr1_geo]
    simp [basis,eq_comm]
  | succ i ih =>
    have he : basis (i+1)=prev (basis i) := by
      funext k
      cases k <;> simp [prev,basis]
    rw [←tr1_basis,he,tr1_twice_prev,tr1_basis]
    cases j <;> simp [prev,ih]



theorem tr1_twice (f : ℕ → S) (i : ℕ) : tr1 (tr1 f) i=R*f i := by
  have hh := tr1_comm (fun b j => Q i j*f b) 0 0
  have hs : Summable (Function.uncurry (fun a b => Q i a * (Q b a * f b))) := by
    apply sum_ord
    intro n
    apply ((Set.finite_Iic (n+i)).prod (Set.finite_Iic (n+n+i))).subset
    rintro ⟨a,b⟩ h
    change ¬ (X:S)^(n+1) ∣ Q i a*(Q b a*f b) at h
    have ha : a ≤ n+i := by
      by_contra! hn
      exact h (dvd_mul_of_dvd_left (Q_bound _ _ _ (by omega)) _)
    refine ⟨ha,?_⟩
    by_contra hn
    change ¬ b ≤ n+n+i at hn
    rw [Q_symm b a] at h
    exact h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Q_bound _ _ _ (by omega)) _) _)
  unfold tr1
  have he (a : ℕ) : Q i a*(∑' b, Q a b*f b) = ∑' b, Q i a*(Q b a*f b) := by
    rw [mul_ts _ (sum_tr1 _ _)]
    exact tsum_congr (fun b => by rw [Q_symm a b])
  simp_rw [he]
  rw [←hs.tsum_comm]
  have hu (b : ℕ) : (∑' a, Q i a*(Q b a*f b))=R*basis b i*f b := by
    rw [←tr1_Q,tr1,ts_mul _ (sum_tr1 _ _)]
    simp only [mul_assoc]
  simp_rw [hu]
  rw [tsum_eq_single i (fun b h => by simp [basis,h])]
  simp [basis]

abbrev Plane := Idx → S
def tr2 (f : Plane) (i : Idx) := tr1 (fun a => tr1 (fun b => f (a,b)) i.2) i.1
def wt2 (i a : Idx) := Q i.1 a.1 * Q i.2 a.2
theorem W_decay (i : Idx) : decay (wt2 i) := (Q_decay _).prod (Q_decay _)
theorem tr2_eq (f : Plane) (i : Idx) : tr2 f i = ∑' a, wt2 i a*f a := by
  rw [((W_decay i).smul f).sum.tsum_prod]
  unfold tr2 tr1
  simp_rw [mul_ts _ (sum_tr1 _ _)]
  simp only [wt2,mul_assoc]
theorem tr2_add (f g : Plane) (i : Idx) :
    tr2 (fun a => f a+g a) i = tr2 f i + tr2 g i := by simp [tr2,tr1_add]
theorem tr2_sub (f g : Plane) (i : Idx) :
    tr2 (fun a => f a-g a) i = tr2 f i - tr2 g i := by simp [tr2,tr1_sub]
theorem tr2_left (c : S) (f : Plane) (i : Idx) :
    tr2 (fun a => c*f a) i = c*tr2 f i := by simp [tr2,tr1_left]
theorem tr2_right (c : S) (f : Plane) (i : Idx) :
    tr2 (fun a => f a*c) i = tr2 f i*c := by simp [tr2,tr1_right]
theorem tr2_comm (f : Idx → Idx → S) (i j : Idx) :
    tr2 (fun a => tr2 (f a) j) i = tr2 (fun b => tr2 (fun a => f a b) i) j := by
  have hs := ((W_decay i).prod (W_decay j)).smul (fun ab => f ab.1 ab.2)
  simp_rw [tr2_eq,mul_ts _ ((W_decay _).smul _).sum]
  have h := Summable.tsum_comm (f:=fun a b => wt2 i a*wt2 j b*f a b) hs.sum
  simpa only [mul_assoc,mul_left_comm] using h.symm

theorem tr2_twice (f : Plane) (i : Idx) : tr2 (tr2 f) i=R^2*f i := by
  have hh (a : ℕ) : tr1 (fun b => tr2 f (a,b)) i.2 = R*tr1 (fun k => f (k,i.2)) a := by
    unfold tr2
    dsimp
    rw [tr1_comm]
    simp_rw [tr1_twice,tr1_left]
  change tr1 (fun a => tr1 (fun b => tr2 f (a,b)) i.2) i.1 = _
  simp_rw [hh,tr1_left,tr1_twice]
  ring



def shift (b : Bool) (f : ℕ → S) : ℕ → S := if b then prev f else nex f
def rx (b : Bool) (f : Plane) (v : Idx) := shift b (fun i => f (i,v.2)) v.1
def ry (b : Bool) (f : Plane) (v : Idx) := shift b (fun i => f (v.1,i)) v.2
theorem rx_add (b) (f g : Plane) : rx b (f+g)=rx b f + rx b g := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases i <;> simp [rx,shift,prev,nex]
theorem ry_add (b) (f g : Plane) : ry b (f+g)=ry b f + ry b g := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases j <;> simp [ry,shift,prev,nex]
theorem rx_sub (b) (f g : Plane) : rx b (f-g)=rx b f - rx b g := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases i <;> simp [rx,shift,prev,nex]
theorem ry_sub (b) (f g : Plane) : ry b (f-g)=ry b f - ry b g := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases j <;> simp [ry,shift,prev,nex]
theorem rx_sc (b) (c : S) (f : Plane) : rx b (c • f)=c • rx b f := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases i <;> simp [rx,shift,prev,nex]
theorem ry_sc (b) (c : S) (f : Plane) : ry b (c • f)=c • ry b f := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases j <;> simp [ry,shift,prev,nex]
theorem rx_ry (b) (f : Plane) : rx b (ry b f) = ry b (rx b f) := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases i <;> cases j <;> rfl

theorem tr1_shift (b) (f : ℕ → S) (i : ℕ) : tr1 (shift b f) i =
    T*tr1 f i - shift b (tr1 f) i + T*shift b (tr1 (shift b f)) i := by
  cases b
  · exact tr1_nex f i
  · exact tr1_prev f i

theorem tr2_rx (b : Bool) (f : Plane) :
    tr2 (rx b f) = T • tr2 f - rx b (tr2 f) + T • rx b (tr2 (rx b f)) := by
  funext v
  rcases v with ⟨i,j⟩
  let v := fun i => tr1 (fun h => f (i,h)) j
  have hh : (fun a => tr1 (fun h => rx b f (a,h)) j) = shift b v := by
    funext a
    cases b <;> cases a <;> simp [shift,rx,nex,prev,v,tr1]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,rx,tr2] at *
  rw [hh]
  exact tr1_shift b v i
theorem tr2_swap (f : Plane) (v : Idx) :
    tr2 f v = tr2 (fun a => f a.swap) v.swap :=
  tr1_comm (fun i j => f (i,j)) _ _
theorem tr2_ry (b : Bool) (f : Plane) :
    tr2 (ry b f) = T • tr2 f - ry b (tr2 f) + T • ry b (tr2 (ry b f)) := by
  funext v
  have e := congrFun (tr2_rx b (fun a => f a.swap)) v.swap
  have hh (g : Plane) (v : Idx) : tr2 (fun a => g a.swap) v = tr2 g v.swap :=
    (tr2_swap g v.swap).symm
  have he : rx b (fun a => f a.swap) = fun a => ry b f a.swap := rfl
  rw [he,funext (hh (ry b f)),funext (hh f)] at e
  exact e



def Nop (b : Bool) (f : Plane) :=
  f - T • (rx b f+ry b f) + T^2 • ry b (rx b f)
def Lop (b : Bool) (f : Plane) := f - T^2 • ry b (rx b f)
def resol (b : Bool) (f g : Plane) := Lop b f = G • Nop b g

theorem Nadd (b : Bool) (f g : Plane) : Nop b (f+g)=Nop b f+Nop b g := by
  simp only [Nop,rx_add,ry_add,smul_add]
  abel
theorem Nsc (b : Bool) (c : S) (f : Plane) : Nop b (c • f)=c • Nop b f := by
  simp only [Nop,rx_sc,ry_sc,smul_add,smul_sub]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem NTX (b : Bool) (f : Plane) : Nop b (tr2 (rx b f)) =
    T • tr2 f - rx b (tr2 f) - T^2 • ry b (tr2 f) + T • ry b (rx b (tr2 f)) := by
  have h := congrArg (fun w : Plane => w - T • ry b w) (tr2_rx b f)
  simp only [ry_add,ry_sub,ry_sc] at h
  unfold Nop
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  linear_combination hi

theorem NTY (b : Bool) (f : Plane) : Nop b (tr2 (ry b f)) =
    T • tr2 f - ry b (tr2 f) - T^2 • rx b (tr2 f) + T • ry b (rx b (tr2 f)) := by
  have h := congrArg (fun w : Plane => w - T • rx b w) (tr2_ry b f)
  simp only [rx_add,rx_sub,rx_sc,rx_ry] at h
  unfold Nop
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  linear_combination hi

theorem NT (b : Bool) (f g : Plane) (he : f=g+Z • (rx b f+ry b f)) :
    resol b (tr2 f) (tr2 g) := by
  have hh : tr2 f=tr2 g+Z • (tr2 (rx b f)+tr2 (ry b f)) := by
    conv => lhs;rw [he]
    funext i
    simp only [Pi.add_def,Pi.smul_def,smul_eq_mul,tr2_add,tr2_left]
  have h := congrArg (Nop b) hh
  rw [Nadd,Nsc,Nadd,NTX,NTY] at h
  unfold Nop at h
  unfold resol Lop Nop
  funext i
  have hu := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hu ⊢
  linear_combination G * hu +
    G * (rx b (tr2 f) i + ry b (tr2 f) i - 2*T*ry b (rx b (tr2 f)) i) * Tg -
    (tr2 f i-T^2*ry b (rx b (tr2 f)) i) * Gg



abbrev Mat := Idx → Idx → S
def tr4 (f : Mat) (x y : Idx) := tr2 (fun a => tr2 (f a) y) x
def mt (f : Mat) (x y : Idx) := f y x

theorem tr4_mt (f : Mat) : tr4 (mt f)=mt (tr4 f) := by
  funext x y
  exact (tr2_comm f y x).symm

theorem tr4_resol (b : Bool) (f g : Mat) (he : ∀ j, (fun i => f i j) =
    (fun i => g i j) + Z • (rx b (fun i => f i j)+ry b (fun i => f i j))) (j : Idx) :
    resol b (fun i => tr4 f i j) (fun i => tr4 g i j) := by
  apply NT b (fun a => tr2 (f a) j) (fun a => tr2 (g a) j)
  funext i
  have hv (k : Idx) := congrFun (he k) i
  have h' : f i = fun k => g i k + Z*(rx b (fun a => f a k) i+ry b (fun a => f a k) i) :=
    funext hv
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [h',tr2_add,tr2_left,tr2_add]
  congr 3
  · rcases i with ⟨i,l⟩
    cases b <;> cases i <;> simp [rx,shift,prev,nex,tr2_eq]
  · rcases i with ⟨i,l⟩
    cases b <;> cases l <;> simp [ry,shift,prev,nex,tr2_eq]

def A0 (x y : Idx) := AF Z x.1 y.2 y.1 x.2
def B0 (x y : Idx) := BF Z (x.1+1) (y.2+1) (y.1+1) (x.2+1)
def U0 (x y : Idx) := UF Z x.1 y.2 y.1 x.2
def I0 (x y : Idx) := δ x.1 y.2 y.1 x.2

theorem A_resol (j : Idx) :
    resol false (fun i => tr4 A0 i j) (fun i => tr4 U0 i j) := by
  apply tr4_resol
  intro y;funext x
  exact AF_step zdiv _ _ _ _

theorem B_resol (j : Idx) : resol true (tr4 B0 j) (tr4 U0 j) := by
  have hh := tr4_resol true (mt B0) (mt U0) (by
    intro y;funext x
    exact BF_step zdiv _ _ _ _) j
  rw [tr4_mt,tr4_mt] at hh
  exact hh

theorem U_resol (j : Idx) :
    resol true (fun i => tr4 U0 i j) (fun i => tr4 I0 i j) := by
  apply tr4_resol
  intro y;funext x
  exact UF_step zdiv _ _ _ _

theorem tr4_I (x y : Idx) : tr4 I0 x y = R^2 * (if x=y then 1 else 0) := by
  have e (a : Idx) : tr2 (I0 a) y = wt2 y a := by
    rw [tr2_eq,tsum_eq_single a]
    · simp [I0,δ]
    · intro b hb
      simp [I0,δ,show ¬(a.1=b.1 ∧ b.2=a.2) from fun h => hb (Prod.ext h.1.symm h.2)]
  unfold tr4
  simp_rw [e]
  have h : tr2 (wt2 y) x=R^2 * (if x=y then 1 else 0) := by
    unfold tr2 wt2
    simp_rw [tr1_left,tr1_Q,tr1_right,tr1_Q]
    split_ifs with hxy
    · subst y;simp [basis,pow_two]
    · rcases not_and_or.mp (show ¬(y.1=x.1 ∧ y.2=x.2) from
          fun h => hxy (Prod.ext h.1 h.2).symm) with h|h <;> simp [basis,h]
  exact h



def W (i j : ℕ) : S :=
  if i=j then (if i=0 then 1 else 2*T^(i+j))
  else if i=j+1 ∨ j=i+1 then -T^(i+j) else 0
def EW (i j a b : ℕ) := if a ≤ i ∧ b ≤ j then W (i-a) (j-b) else 0
def mark₀ (i j a b : ℕ) : S := if i=a ∧ j=b then 1 else 0
theorem W_swap (i j) : W i j=W j i := by
  by_cases h : i=j
  · rw [h]
  · simp [W,h,Ne.symm h,add_comm i j,or_comm]
theorem W_succ (i j) :
    W (i+1) (j+1)=T^2*W i j+T^2*mark₀ i j 0 0 := by
  unfold W mark₀
  rw [show i+1+(j+1)=2+(i+j) by omega,pow_add]
  by_cases hi : i=0
  · subst i
    cases j with
    | zero => norm_num;ring
    | succ j => simp
  · simp only [Nat.add_right_cancel_iff,hi,Nat.succ_ne_zero,false_and,if_false,mul_zero,add_zero]
    split_ifs <;> first | ring1 | omega

theorem EW_succ (i j a b) :
    EW (i+1) (j+1) a b - T^2*EW i j a b =
    mark₀ (i+1) (j+1) a b - T*(mark₀ i (j+1) a b+mark₀ (i+1) j a b)+T^2*mark₀ i j a b := by
  by_cases hi : a ≤ i
  · by_cases hj : b ≤ j
    · rw [EW,if_pos (by omega),show i+1-a=i-a+1 by omega,
        show j+1-b=j-b+1 by omega,W_succ,EW,if_pos (by omega)]
      unfold mark₀
      split_ifs <;> first | ring1 | omega
    · unfold EW W mark₀
      split_ifs <;> first | omega | (rw [show i+1-a+(j+1-b)=1 by omega];ring) | ring1
  · unfold EW W mark₀
    split_ifs <;> first | omega | (rw [show i+1-a+(j+1-b)=1 by omega];ring) | ring1

theorem EW_zero (j a b) :
    EW 0 (j+1) a b = mark₀ 0 (j+1) a b - T * mark₀ 0 j a b := by
  unfold EW W mark₀
  split_ifs <;> first | omega | (rw [show 0-a+(j+1-b)=1 by omega];ring) | ring1



theorem EW_flip (i j a b) : EW i j a b = EW j i b a := by
  simp only [EW,and_comm,W_swap]
theorem EW_full (a b : ℕ) : resol true
    (fun i => G*R^2*EW i.1 i.2 a b) (fun i => R^2*mark₀ i.1 i.2 a b) := by
  funext i
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;>
    simp only [Lop,Nop,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ry,rx,shift,
      if_true,prev,mul_zero,zero_add,add_zero,sub_zero]
  · simp [EW,W,mark₀,eq_comm,mul_assoc]
  · rw [EW_zero];ring
  · rename_i i
    rw [EW_flip,EW_zero]
    simp only [mark₀,and_comm];ring
  · rename_i i j
    linear_combination G*R^2 * EW_succ i j a b

theorem resol_unique {b} {f f' g} (ha : resol b f g) (hb : resol b f' g) : f=f' := by
  have hh := ha.trans hb.symm
  funext i
  apply by_powers
  intro n
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have h := congrFun hh i
    simp only [Lop,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [sub_eq_sub_iff_sub_eq_sub.mp h,←mul_sub,pow_succ']
    apply mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0) : (X:S) ∣ T^2)
    rcases i with ⟨i,j⟩
    cases b <;> cases i <;> cases j <;>
      simp [ry,rx,shift,prev,nex] <;> exact ih _

theorem U_formula (x y : Idx) :
    tr4 U0 x y = G*R^2*EW x.1 x.2 y.1 y.2 := by
  have he : (fun i => tr4 I0 i y) = fun i => R^2*mark₀ i.1 i.2 y.1 y.2 := by
    funext i
    rw [tr4_I]
    simp [mark₀,Prod.ext_iff]
  have hu := U_resol y
  rw [he] at hu
  exact congrFun (resol_unique hu (EW_full _ _)) x



def diag (x : Idx) : Idx := (x.1+1,x.2+1)
def col (x : Idx) : Idx := (x.1+1,x.2)
def row (x : Idx) : Idx := (x.1,x.2+1)
def A := tr4 A0
def B := tr4 B0
def C := tr4 U0
def diff (x y : Idx) := A x y - B x y

theorem A_rec (x y : Idx) :
    A x y-T^2*A (diag x) y =
      G*(C x y-T*(C (col x) y+C (row x) y)+T^2*C (diag x) y) :=
  congrFun (A_resol y) x

theorem B_rec (x y : Idx) :
    B x (diag y)-T^2*B x y =
      G*(C x (diag y)-T*(C x (row y)+C x (col y))+T^2*C x y) :=
  congrFun (B_resol x) (diag y)

theorem C_inc (v x y : Idx) : C (x+v) (y+v)=C x y := by
  simp [C,U_formula,EW,Nat.add_sub_add_right]

theorem A_inc (v x y : Idx) : A (x+v) (y+v)=A x y := by
  have hy := A_resol y
  have hh : resol false (fun i => A (i+v) (y+v)) (fun i => C i y) := by
    funext i
    change A (i+v) (y+v)-T^2*A (diag i+v) (y+v) =
      G*(C i y-T*(C (col i) y+C (row i) y)+T^2*C (diag i) y)
    have he := A_rec (i+v) (y+v)
    rw [show diag (i+v)=diag i + v by ext <;> simp [diag,add_right_comm],
      show row (i+v)=row i + v by ext <;> simp [row,add_right_comm],
      show col (i+v)=col i + v by ext <;> simp [col,add_right_comm]] at he
    simp only [C_inc] at he
    exact he
  exact congrFun (resol_unique hh hy) x

theorem A_symm (x y : Idx) : A x y=A y x := by
  have hh : A0=mt A0 := by
    funext u v
    exact AF_swap _ _ _ _ _
  exact congrFun (congrFun ((congrArg tr4 hh).trans (tr4_mt _)) x) y

theorem B_symm (x y : Idx) : B x y=B y x := by
  have hh : B0=mt B0 := by
    funext u v
    unfold B0 mt BF
    rw [← GF_sw Z _]
    apply GF_eq
    intro a
    simp only [binary,dst,allowed,Prod.fst_swap,Prod.snd_swap]
    by_cases h : m a.1=0 ∧ m a.2=0
    · simp only [h.1,h.2,true_and]
      omega
    · tauto
  exact congrFun (congrFun ((congrArg tr4 hh).trans (tr4_mt _)) x) y

theorem diff_symm (x y : Idx) : diff x y=diff y x := by
  unfold diff;rw [A_symm x,B_symm x]

theorem diff_diag (x y : Idx) :
    diff x (diag y)=T^2 * diff x y := by
  have ha := A_rec x (diag y)
  have hb := B_rec x y
  rw [show A (diag x) (diag y) = A x y from A_inc (1,1) x y,
    show C (col x) (diag y)=C x (row y) from C_inc (1,0) x (row y),
    show C (row x) (diag y)=C x (col y) from C_inc (0,1) x (col y),
    show C (diag x) (diag y)=C x y from C_inc (1,1) x y] at ha
  unfold diff
  linear_combination ha-hb



def drive (x : Idx) :=
  W x.1 x.2 - T*(W (x.1+1) x.2 + W x.1 (x.2+1)) + T^2*W (x.1+1) (x.2+1)

theorem drive_diag (x : Idx) :
    drive (diag x)=T^2*drive x+T^2*mark₀ x.1 x.2 0 0 := by
  rcases x with ⟨i,j⟩
  simp only [drive,diag]
  rw [W_succ i j,W_succ (i+1) j,W_succ i (j+1),W_succ (i+1) (j+1),W_succ i j]
  simp [mark₀]
  ring

theorem A_drive (x : Idx) :
    A x 0 - T^2*A (diag x) 0 = G^2*R^2*drive x := by
  rw [A_rec]
  simp [drive,C,U_formula,EW,diag,col,row]
  ring

theorem A_delta (x : Idx) :
    A (diag x) 0 - T^2*A x 0 = G^2*R^2*T^2*mark₀ x.1 x.2 0 0 := by
  apply by_powers
  intro n
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h := ih (diag x)
    simp [mark₀,diag] at h
    have h' : (X:S)^n ∣ (A (diag (diag x)) 0 - T^2*A (diag x) 0) := h
    have ha := A_drive (diag x)
    rw [drive_diag] at ha
    have he : (A (diag x) 0-T^2*A x 0)-G^2*R^2*T^2*mark₀ x.1 x.2 0 0 =
        T^2*(A (diag (diag x)) 0 - T^2*A (diag x) 0) := by
      linear_combination ha - T^2*A_drive x
    rw [he,pow_succ']
    exact mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) h'

theorem A_axis_zero (x : Idx) : (1-T^4)*A x 0 =
    G^2*R^2*(drive x + T^4*mark₀ x.1 x.2 0 0) := by
  linear_combination A_drive x + T^2*A_delta x

theorem A_swap (x y : Idx) : A x.swap y.swap = A x y := by
  have hh : resol false (fun i => A i.swap y.swap) (fun i => C i y) := by
    funext i
    have hc (a) : C (Prod.swap a) (Prod.swap y)=C a y := by
      unfold C;rw [U_formula,U_formula];exact congrArg _ (EW_flip _ _ _ _)
    have ha := A_rec i.swap y.swap
    rw [show col i.swap=(row i).swap from rfl,show row i.swap=(col i).swap from rfl,
      show diag i.swap=(diag i).swap from rfl,hc,hc,hc,hc,add_comm (C (row i) y)] at ha
    exact ha
  exact congrFun (resol_unique hh (A_resol y)) x

theorem B_swap (x y : Idx) : B x.swap y.swap = B x y := by
  have hh : resol true (fun i => B x.swap i.swap) (C x) := by
    have he (f : Plane) : (fun i => Nop true f i.swap) = Nop true (fun j => f j.swap) := by
      funext a;rcases a with ⟨i,j⟩
      cases i <;> cases j <;> simp [Nop,ry,rx,shift,prev,add_comm]
    have hc : (fun i => tr4 U0 x.swap i.swap) = C x := by
      funext i
      unfold C;rw [U_formula,U_formula];exact congrArg _ (EW_flip _ _ _ _)
    have ht := congrArg (fun f : Plane => fun j : Idx => f j.swap) (B_resol x.swap)
    unfold resol
    rw [←hc,←he]
    funext j
    have hv := congrFun ht j
    rcases j with ⟨a,b⟩
    cases a <;> cases b <;> simpa [Lop,rx,ry,shift,prev,B] using hv
  exact congrFun (resol_unique hh (B_resol x)) y



def coeffBand (r : ℕ) : S :=
  if r=0 then T^2+4*T^4+T^6 else if r=1 then -2*T^3*(1+T^2)
  else if r=2 then T^4 else 0
def Δ (x y : Idx) := Nat.dist (x.1+y.2) (x.2+y.1)
def dig (x y : Idx) : S :=
  T^(2*min (x.1+y.1) (x.2+y.2)) *
    (coeffBand (Δ x y) + if x.1=x.2 ∧ y.1=y.2 then T^2-T^6 else 0)
def identityD (x y : Idx) :=
  (1-T^4) * diff x y = G^2*R^2*dig x y

theorem dig_symm (x y : Idx) : dig x y=dig y x := by
  simp only [dig,Δ,Nat.dist,add_comm x.1 y.1,add_comm x.2 y.2,
    add_comm x.1 y.2,add_comm x.2 y.1,and_comm]
  rw [Nat.add_comm (_-_) (_-_)]
theorem dig_swap (x y : Idx) : dig x.swap y.swap=dig x y := by
  simp only [dig,Δ,Prod.fst_swap,Prod.snd_swap,min_comm (x.2+y.2),
    Nat.dist_comm (x.2+y.1),eq_comm (a:=x.2) (b:=x.1),eq_comm (a:=y.2) (b:=y.1)]
theorem dig_diag (x y : Idx) : dig x (diag y)=T^2*dig x y := by
  have hm : min (x.1+(y.1+1)) (x.2+(y.2+1))=min (x.1+y.1) (x.2+y.2)+1 := by omega
  have he : Δ x (diag y)=Δ x y := by simp only [Δ,diag,Nat.dist];omega
  unfold dig
  rw [he]
  simp only [diag,hm,Nat.add_right_cancel_iff]
  rw [show 2*(min (x.1+y.1) (x.2+y.2)+1)=2+2*min (x.1+y.1) (x.2+y.2) by omega,
    pow_add,mul_assoc]

theorem ident_swap (x y : Idx) : identityD x.swap y.swap ↔ identityD x y := by
  simp only [identityD,diff,A_swap,B_swap,dig_swap]
theorem ident_symm (x y : Idx) : identityD x y ↔ identityD y x := by
  unfold identityD;rw [diff_symm x y,dig_symm x y]
theorem ident_diag (x y : Idx) (h : identityD x y) : identityD x (diag y) := by
  unfold identityD at *
  rw [dig_diag,diff_diag]
  linear_combination T^2*h

theorem B_col (x : Idx) (n : ℕ) :
    B x (n+1,0)=G*(C x (n+1,0)-T*C x (n,0)) := by
  have h := congrFun (B_resol x) (n+1,0)
  simpa [Nop,Lop,ry,rx,shift,prev,B,C] using h
theorem B_zero (x : Idx) : B x 0=G*C x 0 := by
  have h := congrFun (B_resol x) (0,0)
  change B x 0=G*C x 0
  simpa [Nop,Lop,ry,rx,shift,prev,B,C,Prod.mk_zero_zero] using h



theorem A_ll (n k : ℕ) : (1-T^4)*A (n+k,0) (k,0) =
    G^2*R^2*(drive (n,0) + T^4*mark₀ n 0 0 0) := by
  rw [show A (n+k,0) (k,0)=A (n,0) 0 by simpa using A_inc (k,0) (n,0) 0]
  exact A_axis_zero _
theorem B_ll (n k : ℕ) : B (n+k,0) (k,0)=
    G^2*R^2*(W n 0 - if k=0 then 0 else T*W (n+1) 0) := by
  cases k with
  | zero =>
    rw [show B (n+0,0) (0,0)=G*C (n,0) 0 from B_zero _]
    simp [C,U_formula,EW];ring
  | succ k =>
    rw [B_col]
    simp only [C,U_formula,EW,if_neg (Nat.succ_ne_zero _)]
    rw [if_pos (by omega),if_pos (by omega),show n+(k+1)-(k+1)=n by omega,
      show n+(k+1)-k=n+1 by omega]
    ring

theorem drive_ll (n k : ℕ) : drive (n,0) + T^4*mark₀ n 0 0 0 -
    (1-T^4)*(W n 0 - if k=0 then 0 else T*W (n+1) 0) =
    coeffBand n + if n=0 ∧ k=0 then T^2-T^6 else 0 := by
  by_cases h : n≤2
  · interval_cases n <;> by_cases hk : k=0 <;>
      norm_num [drive,W,mark₀,coeffBand,hk] <;> ring
  have he : W n 0 = 0 := by unfold W;rw [if_neg (by omega),if_neg (by omega)]
  have hf : W (n+1) 0 = 0 := by unfold W;rw [if_neg (by omega),if_neg (by omega)]
  have hg : W n 1 = 0 := by unfold W;rw [if_neg (by omega),if_neg (by omega)]
  have hi : W (n+1) 1 = 0 := by unfold W;rw [if_neg (by omega),if_neg (by omega)]
  have hb : coeffBand n=0 := by unfold coeffBand;split_ifs <;> first|omega|rfl
  simp [drive,he,hf,hg,hi,hb,mark₀,show n≠0 by omega]

theorem ident_ll (n k : ℕ) : identityD (n+k,0) (k,0) := by
  have hh : dig (n+k,0) (k,0) = coeffBand n + if n=0 ∧ k=0 then T^2-T^6 else 0 := by
    have h : Δ (n+k,0) (k,0) = n := by simp only [Δ,Nat.dist];omega
    simp [dig,h,and_assoc]
  unfold identityD diff
  rw [mul_sub,A_ll,B_ll,hh,← drive_ll]
  ring



theorem W_tall (n : ℕ) : W (n+2) 0=0 := by
  unfold W;rw [if_neg (by omega),if_neg (by omega)]

theorem edge_op (n k : ℕ) : diff (n+1,0) (0,k+1) = T^2*A (n+2,0) (0,k) := by
  have hb : B (n+1,0) (0,k+1) =
      G*(C (n+1,0) (0,k+1)-T*C (n+1,0) (0,k)) := by
    have h := congrFun (B_resol (n+1,0)) (0,k+1)
    simpa [Nop,Lop,ry,rx,shift,prev,B,C] using h
  have ha := A_rec (n+1,0) (0,k+1)
  have h₁ : A (diag (n+1,0)) (0,k+1) = A (n+2,0) (0,k) :=
    A_inc (0,1) (n+2,0) (0,k)
  have h₂ : C (row (n+1,0)) (0,k+1) = C (n+1,0) (0,k) :=
    C_inc (0,1) (n+1,0) (0,k)
  have h₃ : C (col (n+1,0)) (0,k+1)=0 := by simp [C,U_formula,EW,col]
  have h₄ : C (diag (n+1,0)) (0,k+1)=0 := by
    rw [show C (diag (n+1,0)) (0,k+1)=C (n+2,0) (0,k) from C_inc (0,1) (n+2,0) (0,k)]
    cases k <;> simp [C,U_formula,EW,W_tall]
  rw [h₁,h₂,h₃,h₄] at ha
  unfold diff
  linear_combination ha-hb

theorem A_op_zero (n k : ℕ) : (1-T^4)*A (n+2,0) (0,k) =
    if n=0 ∧ k=0 then G^2*R^2*T^4 else 0 := by
  induction k generalizing n with
  | zero =>
    have he := A_ll (n+2) 0
    rw [Nat.add_zero] at he
    have hn := drive_ll (n+2) 0
    simp only [W_tall,if_true,sub_zero,mul_zero,Nat.succ_ne_zero,false_and,if_false,add_zero] at hn
    rw [he,hn]
    unfold coeffBand
    by_cases h : n=0 <;> simp [h]
  | succ k ih =>
    have hb : B (n+2,0) (0,k+1) = 0 := by
      have h := congrFun (B_resol (n+2,0)) (0,k+1)
      cases k <;> simpa [Nop,Lop,ry,rx,shift,prev,B,U_formula,EW,W_tall] using h
    have ha := edge_op (n+1) k
    unfold diff at ha
    rw [hb,sub_zero] at ha
    rw [ha,mul_left_comm,ih (n+1)]
    simp

theorem ident_op (n k : ℕ) : identityD (n+1,0) (0,k+1) := by
  have h : Δ (n+1,0) (0,k+1) = n+k+2 := by simp only [Δ,Nat.dist];omega
  unfold identityD
  rw [edge_op,mul_left_comm,A_op_zero]
  by_cases h' : n=0 ∧ k=0
  · obtain ⟨rfl,rfl⟩ := h'
    norm_num [dig,Δ,Nat.dist,coeffBand];ring
  have he : coeffBand (n+k+2)=0 := by unfold coeffBand;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp [dig,h,he,h']



theorem same_axis (i j : ℕ) : identityD (i,0) (j,0) := by
  rcases le_total j i with h|h
  · simpa only [Nat.sub_add_cancel h] using ident_ll (i-j) j
  · exact (ident_symm _ _).mpr (by simpa only [Nat.sub_add_cancel h] using ident_ll (j-i) i)
theorem opp_axis (i j : ℕ) : identityD (i,0) (0,j) := by
  cases i with
  | zero => exact (ident_swap (0,0) (j,0)).mpr (same_axis 0 j)
  | succ i =>
    cases j with
    | zero => exact same_axis (i+1) 0
    | succ j => exact ident_op i j

theorem from_axis (x : Idx) (ha : ∀ i, identityD x (i,0))
    (hb : ∀ j, identityD x (0,j)) (y : Idx) : identityD x y := by
  rcases y with ⟨i,j⟩
  induction i generalizing j with
  | zero => exact hb j
  | succ i ih =>
    cases j with
    | zero => exact ha _
    | succ j => exact ident_diag _ (i,j) (ih j)

theorem matrixD (x y : Idx) : (1-T^4)*diff x y = G^2*R^2*dig x y := by
  have he (i : ℕ) (v : Idx) := from_axis (i,0) (same_axis i) (opp_axis i) v
  apply from_axis x _ _ y
  · intro i;exact (ident_symm _ _).mpr (he i x)
  · intro j
    apply (ident_symm _ _).mpr
    exact (ident_swap (j,0) x.swap).mpr (he j x.swap)



def reframe (f : Mat) (x y : Idx) := f (x.1,y.2) (y.1,x.2)
theorem tr4_reframe (f : Mat) (x y : Idx) :
    tr4 (reframe f) x y = reframe (tr4 f) x y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨a,b⟩
  unfold tr4 reframe tr2
  dsimp only
  congr 1
  funext p
  have he (q : ℕ) : tr1 (fun r => tr1 (fun s => f (p,s) (r,q)) b) a =
      tr1 (fun s => tr1 (fun r => f (p,s) (r,q)) a) b := tr1_comm _ _ _
  simp_rw [he]
  rw [tr1_comm (fun q s => tr1 (fun r => f (p,s) (r,q)) a)]
  simp_rw [tr1_comm (fun q r => f (p,_) (r,q))]

def e₀ (x : Idx) : S := if x=0 then 1 else 0
def geom (x : Idx) := T^(x.1+x.2)
theorem tr2_geom (x : Idx) : tr2 geom x=R^2*e₀ x := by
  have he : geom = fun i : Idx => geo i.1*geo i.2 := by funext i;exact pow_add _ _ _
  rw [he]
  unfold tr2
  simp only [tr1_left,tr1_geo,tr1_right,e₀,Prod.ext_iff]
  split_ifs <;> first | simp_all [pow_two] | ring

def K0 (x y : Idx) := EF Z (x.1+1) (x.2+1) (y.1+1) (y.2+1)
def strip (x y : Idx) := reframe dig x y - T^6*e₀ x*e₀ y
theorem K0_eq (x y : Idx) :
    K0 x y=reframe A0 x y-reframe B0 x y-G*T^6*(geom x*geom y) := by
  have he : AF Z (x.1+1) (x.2+1) (y.1+1) (y.2+1) = reframe A0 x y := by
    unfold reframe A0; apply GF_eq
    intro a
    simp [dst];omega
  rw [K0,reflection_eq zdiv,he,RF_base zdiv Tg Gg]
  simp only [geom,reframe,B0]
  rw [show x.1+1+(x.2+1)+(y.1+1)+(y.2+1)+2=6+(x.1+x.2)+(y.1+y.2) by omega,
    pow_add,pow_add]
  ring

theorem K0_tr (x y : Idx) :
    (1-T^4)*tr4 K0 x y=G^2*R^2*strip x y := by
  have hh : tr4 K0 x y= reframe diff x y - G*T^6*(R^2*e₀ x*(R^2*e₀ y)) := by
    have e (i : Idx) : tr2 (K0 i) y =
        tr2 (reframe A0 i) y-tr2 (reframe B0 i) y-G*T^6*(geom i*(R^2*e₀ y)) := by
      rw [funext (K0_eq i),tr2_sub,tr2_sub,tr2_left,tr2_left,tr2_geom]
    unfold tr4
    simp_rw [e,tr2_sub,tr2_left,tr2_right,tr2_geom]
    change tr4 (reframe A0) x y - tr4 (reframe B0) x y - _ = _
    rw [tr4_reframe,tr4_reframe]
    rfl
  rw [hh,mul_sub]
  unfold reframe strip
  rw [matrixD]
  have hf : (1-T^4)*R^2=G := by
    unfold G
    change (1-T^4)*R^2=(1+T^2)*R
    linear_combination (1+T^2)*R*Rq
  unfold reframe
  linear_combination -G*T^6*R^2*e₀ x*e₀ y*hf



theorem dvd_sumInf {f : ι → S} (n : ℕ) (h : ∀ i, (X:S)^n ∣ f i) :
    (X:S)^n ∣ ∑' i, f i := by
  by_cases hs : Summable f
  · apply X_pow_dvd_iff.mpr
    intro j hj
    have he := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ |>.mp hs.hasSum) j
    have hh (i : ι) : coeff j (f i)=0 := X_pow_dvd_iff.mp (h i) j hj
    simpa [hh] using he.tsum_eq.symm
  · simp [tsum_eq_zero_of_not_summable hs]

theorem decay_fibers {f : ι → S} {g : ι → κ → S} (h : decay f)
    (h' : ∀ i, decay (g i)) :
    decay (fun p : ι × κ => f p.1*g p.1 p.2) := by
  intro n
  let l := {a | ¬(X:S)^(n+1) ∣ f a}
  have hf : Set.Finite l := h n
  apply (hf.biUnion (fun i _ => (h' i n).image (fun j => (i,j)))).subset
  rintro ⟨i,j⟩ hh
  apply Set.mem_biUnion (show i ∈ l from fun he => hh (dvd_mul_of_dvd_left he _))
  exact ⟨j,fun he => hh (dvd_mul_of_dvd_right he _),rfl⟩

theorem wt2_symm (i j : Idx) : wt2 i j = wt2 j i := by
  unfold wt2
  rw [Q_symm i.1 j.1,Q_symm i.2 j.2]

theorem decay_tr (f : Plane) (h : decay f) : decay (tr2 f) := by
  have hf := decay_fibers h W_decay
  intro n
  apply ((hf n).image Prod.snd).subset
  intro i hi
  change ¬(X:S)^(n+1) ∣ tr2 f i at hi
  rw [tr2_eq] at hi
  by_contra hh
  apply hi
  apply dvd_sumInf
  intro j
  rw [wt2_symm,mul_comm]
  by_contra he
  exact hh ⟨(j,i),he,rfl⟩

def F0 (x : Idx) := WF Z (x.1+1) (x.2+1)
def V0 := tr2 F0
theorem F_decay : decay F0 := by
  intro n
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨i,j⟩ he
  by_contra hh
  change ¬ (i ≤ n ∧ j ≤ n) at hh
  apply he
  apply dvd_sumInf
  rintro ⟨x,y⟩
  split_ifs with h
  · obtain ⟨hu,hd,_⟩ := h
    apply (pow_dvd_pow_of_dvd zdiv _).trans
    apply pow_dvd_pow
    simp only [wt,len]
    dsimp only at hu hd
    omega
  · exact dvd_zero _

theorem V_decay : decay V0 := decay_tr _ F_decay



def dot (f g : Plane) := ∑' i, f i*g i
def act (m : Mat) (f : Plane) (i : Idx) := dot f (m i)
theorem dot_left (a : S) (f g : Plane) (h : decay f) :
    dot (fun i => a*f i) g=a*dot f g := by
  rw [dot,dot,mul_ts _ (h.smul g).sum]
  exact tsum_congr (fun i => mul_assoc _ _ _)
theorem dot_right (a : S) (f g : Plane) (h : decay f) :
    dot f (fun i => a*g i)=a*dot f g := by
  rw [dot,dot,mul_ts _ (h.smul g).sum]
  exact tsum_congr (fun i => mul_left_comm _ _ _)

theorem dot_tr (f g : Plane) (h : decay f) : dot (tr2 f) g = dot f (tr2 g) := by
  have ht := (decay_fibers h W_decay).smul (fun p => g p.2)
  have he (i) : Summable (fun j => wt2 i j*f j) := ((W_decay i).smul f).sum
  unfold dot
  simp_rw [tr2_eq,ts_mul _ (he _),mul_ts _ ((W_decay _).smul _).sum]
  have hh := Summable.tsum_comm (f:=fun a b => f a*wt2 a b*g b) ht.sum
  refine Eq.trans ?_ (hh.trans ?_)
  · apply tsum_congr
    intro b
    apply tsum_congr
    intro a
    rw [wt2_symm b a,mul_comm (wt2 a b)]
  · simp only [mul_assoc]

theorem tr_act (f : Plane) (m : Mat) (h : decay f) (i : Idx) :
    tr2 (act m f) i = dot f (fun j => tr2 (fun a => m a j) i) := by
  rw [tr2_eq]
  unfold act dot
  simp_rw [tr2_eq,mul_ts _ (h.smul _).sum,mul_ts _ ((W_decay i).smul _).sum]
  have hd := (h.prod (W_decay i)).smul (fun ab => m ab.2 ab.1)
  have hh := Summable.tsum_comm (f:=fun a b => f a*wt2 i b*m b a) hd.sum
  simpa only [mul_assoc,mul_left_comm] using hh

theorem tr_act_tr (f : Plane) (m : Mat) (h : decay f) (i : Idx) :
    R^2*tr2 (act m f) i = act (tr4 m) (tr2 f) i := by
  let g := fun j => tr2 (fun a => m a j) i
  have e : tr4 m i = tr2 g := funext fun j => tr2_comm _ _ _
  rw [tr_act _ _ h,act,e,dot_tr _ _ h]
  simp_rw [show tr2 (tr2 g)=(fun j => R^2*g j) by funext j;exact tr2_twice _ _,dot_right _ f g h]
  rfl



theorem F_eq : F0 = fun x => ((1+T^2)*T^2)*geom x + Z^2*act K0 F0 x := by
  funext x
  rw [F0,transfer zdiv,EF_boundary zdiv Tg Gg _ _ _ _ (Or.inr ⟨rfl,rfl⟩),Gq,act,dot,
    mul_ts _ (F_decay.smul _).sum]
  congr 1
  · unfold geom
    rw [show x.1+1+(x.2+1)+0+0 = 2+(x.1+x.2) by omega,pow_add,mul_assoc]
  · apply tsum_congr
    intro i
    unfold F0 K0
    ring

theorem V_eq (x : Idx) :
    V0 x=(1+T^2)*T^2*(R^2*e₀ x)+Z^2*tr2 (act K0 F0) x := by
  change tr2 F0 x=_
  rw [F_eq,tr2_add,tr2_left,tr2_geom,tr2_left]
  rw [←F_eq]

theorem V_origin :
    WF Z 0 0 = (1+T^2) + (Z^2*(1+T^2)*T^2)*V0 0 := by
  rw [transfer zdiv,EF_boundary zdiv Tg Gg _ _ _ _ (Or.inl ⟨rfl,rfl⟩),Gq]
  have he : V0 0=dot F0 geom := by
    unfold V0 dot
    rw [tr2_eq]
    apply tsum_congr
    intro i
    change Q 0 i.1*Q 0 i.2*F0 i=F0 i*T^(i.1+i.2)
    rw [Q,Q,pow_add,mul_comm]
  rw [he,dot,mul_ts _ (F_decay.smul _).sum]
  simp only [Nat.add_zero,pow_zero,mul_one]
  congr 1
  apply tsum_congr
  intro i
  rw [EF_boundary zdiv Tg Gg _ _ _ _ (Or.inl ⟨rfl,rfl⟩),Gq]
  unfold F0 geom
  rw [show 0+0+(i.1+1)+(i.2+1)=2+(i.1+i.2) by omega,pow_add]
  ring

theorem Rnz : R ≠ 0 := by
  intro h
  have := Rq; rw [h,zero_mul] at this; exact zero_ne_one this
theorem V_act (x : Idx) :
    (1-T^4)*tr2 (act K0 F0) x = G^2 * act strip V0 x := by
  have hh (x : Idx) : (1-T^4)*dot V0 (tr4 K0 x)=G^2*R^2*dot V0 (strip x) := by
    rw [←dot_right _ _ _ V_decay,←dot_right _ _ _ V_decay]
    exact congrArg (dot V0) (funext (K0_tr x))
  apply mul_left_cancel₀ (pow_ne_zero 2 Rnz)
  rw [mul_left_comm,tr_act_tr _ _ F_decay]
  unfold act
  change (1-T^4)*dot V0 (tr4 K0 x)=_
  rw [hh]
  ring

theorem layer_step (x : Idx) :
    (1-T^4)*(V0 x-(1+T^2)*T^2*R^2*e₀ x)=T^2*R^2*act strip V0 x := by
  have he : Z*G=T*R := by
    change Z*((1+T^2)*R)=_
    rw [←mul_assoc,←Tg]
  rw [V_eq,←mul_assoc (a:=(1+T^2)*T^2),add_sub_cancel_left,mul_left_comm,V_act,
    ←mul_assoc (a:=Z^2),←mul_pow,he,mul_pow]


theorem e₀_swap (x : Idx) : e₀ x.swap=e₀ x := by
  simp [e₀,Prod.ext_iff,and_comm]
theorem strip_swap (x y : Idx) : strip x.swap y.swap=strip x y := by
  rw [strip,strip,e₀_swap,e₀_swap]
  unfold reframe
  change dig ((y.1,x.2) : Idx).swap ((x.1,y.2) : Idx).swap - _ = _
  rw [dig_swap,dig_symm]

theorem v_symm (x : Idx) : V0 x.swap=V0 x := by
  have H (n : ℕ) (i : Idx) : (X:S)^n ∣ V0 i.swap - V0 i := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      have he : (X:S)^n ∣ act strip V0 i.swap - act strip V0 i := by
        unfold act dot
        rw [←(Equiv.prodComm ℕ ℕ).tsum_eq (fun y => V0 y * strip i.swap y)]
        have hs : Summable (fun y : Idx => V0 y.swap * strip i.swap y.swap) :=
          (V_decay.smul (strip i.swap)).sum.comp_injective Prod.swap_injective
        simp only [Equiv.prodComm_apply]
        rw [←hs.tsum_sub (V_decay.smul (strip i)).sum]
        apply dvd_sumInf
        intro y
        rw [strip_swap,←sub_mul]
        exact dvd_mul_of_dvd_left (ih y) _
      have e := layer_step i.swap
      rw [e₀_swap] at e
      have hh : V0 i.swap - V0 i=T^4*(V0 i.swap - V0 i)+
          T^2*R^2*(act strip V0 i.swap - act strip V0 i) := by
        linear_combination e - layer_step i
      rw [hh,pow_succ',show T^4=(X:S)*T^3 by exact pow_succ' _ 3]
      apply dvd_add
      · rw [mul_assoc]
        exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih i) _)
      · rw [pow_two,mul_assoc,mul_assoc]
        exact mul_dvd_mul tdiv (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right he _) _)
  ext n
  exact sub_eq_zero.mp (by simpa using X_pow_dvd_iff.mp (H (n+1) x) n (Nat.lt_succ_self _))

abbrev S₂ := PowerSeries (ZMod 2)
def red : S →+* S₂ := PowerSeries.map (Int.castRingHom (ZMod 2))
theorem red_ts {f : ι → S} (h : Summable f) :
    red (∑' i, f i) = ∑' i, red (f i) := by
  symm
  apply HasSum.tsum_eq
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hn := (WithPiTopology.hasSum_iff_hasSum_coeff ℤ |>.mp h.hasSum) n
  simp only [red,coeff_map]
  exact hn.map (Int.castRingHom (ZMod 2)) (continuous_of_discreteTopology)

theorem tm2 : (2:S₂)=0 := by
  have h : (2:ZMod 2)=0 := by decide
  have e := congrArg (PowerSeries.C (R:=ZMod 2)) h
  rwa [map_ofNat,map_zero] at e

theorem add2 (a : S₂) : a+a=0 := by rw [←two_mul,tm2,zero_mul]

theorem diag_red (f : Plane) (h : Summable f) (e : ∀ i : Idx, f i.swap=f i) :
    red (∑' i, f i) = ∑' j : ℕ, red (f (j,j)) := by
  let g := ({i : Idx | i.1 < i.2} : Set Idx).indicator f
  let k := ({i : Idx | i.1=i.2} : Set Idx).indicator f
  have hg : Summable g := h.indicator _
  have hk : Summable k := h.indicator _
  have hh : Summable (fun i : Idx => g i.swap) := hg.comp_injective Prod.swap_injective
  have he : ∑' i, f i = (∑' i, g i) + (∑' i, g i) + (∑' i, k i) := by
    have em : ∑' i : Idx, g i.swap = ∑' i, g i := (Equiv.prodComm ℕ ℕ).tsum_eq g
    rw [show (∑' i, g i) + (∑' i, g i) = (∑' i, g i) + (∑' i : Idx, g i.swap) by rw [em],←hg.tsum_add hh,←(hg.add hh).tsum_add hk]
    apply tsum_congr
    intro i
    simp only [g,k,Set.indicator,Set.mem_setOf_eq,Prod.fst_swap,Prod.snd_swap,e]
    split_ifs <;> try omega
    all_goals simp
  rw [he,map_add,map_add,add2,zero_add,red_ts hk]
  let a : ℕ → Idx := fun j => (j,j)
  have ha : Function.Injective a := fun i j h => congrArg Prod.fst h
  rw [←ha.tsum_eq]
  · simp [a,k,Set.indicator]
  · rintro ⟨i,j⟩ h
    by_cases h' : i=j
    · subst j;exact ⟨i,rfl⟩
    · exact False.elim (h (by simp [k,Set.indicator,h']))

def u2 (i : ℕ) := red (V0 (i,i))
theorem diag_act (i : ℕ) :
    red (act strip V0 (i,i)) = ∑' j : ℕ, u2 j * red (strip (i,i) (j,j)) := by
  unfold act dot
  rw [diag_red _ (V_decay.smul (strip (i,i))).sum]
  · simp only [map_mul,u2]
  · intro x
    rw [v_symm,show strip (i,i) (Prod.swap x)=strip (i,i) x from strip_swap (i,i) x]
theorem redT : red T = X := PowerSeries.map_X _
theorem tm4 : (4:S₂)=0 := by rw [show (4:S₂)=2+2 by norm_num,tm2,add_zero]
theorem strip_diag (i j : ℕ) :
    red (strip (i,i) (j,j)) =
      (if i+1=j then X^(4*i+6) else 0) + (if j+1=i then X^(4*j+6) else 0)
      - (if i=0 ∧ j=0 then X^6 else 0) := by
  have h0 : red (T^6 * e₀ (i,i) * e₀ (j,j)) = (if i=0 ∧ j=0 then X^6 else 0) := by
    simp only [e₀,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,and_self]
    split_ifs <;> simp_all [redT]
  rw [strip,map_sub,h0]
  congr 1
  unfold reframe dig Δ
  dsimp only
  rw [add_comm j i,min_self]
  by_cases h : i=j
  · subst j
    simp only [Nat.dist_self,coeffBand,↓reduceIte, and_self,eq_self_iff_true,map_mul,map_pow,redT,
      map_add,map_sub,map_ofNat,tm4,zero_mul,add_zero,Nat.succ_ne_self]
    rw [show (X^2 + X^6 + (X^2-X^6):S₂)=0 by rw [show ∀ a b : S₂, a+b+(a-b)=a+a by intros;ring,add2],mul_zero]
  have h' : ¬(i=j ∧ j=i) := by tauto
  have h1 : Nat.dist (i+i) (j+j) ≠ 0 := by simp only [Nat.dist];omega
  have h2 : Nat.dist (i+i) (j+j) ≠ 1 := by simp only [Nat.dist];omega
  rw [if_neg h',add_zero,coeffBand,if_neg h1,if_neg h2]
  split_ifs <;> try (simp only [Nat.dist] at *;omega)
  all_goals simp only [map_mul,map_pow,redT,map_zero,mul_zero,add_zero,zero_add,←pow_add]
  all_goals congr 1 <;> omega

theorem act_pos (i : ℕ) : red (act strip V0 (i+1,i+1)) =
    u2 (i+2) * X^(4*i+10) + u2 i * X^(4*i+6) := by
  rw [diag_act,tsum_eq_sum (s:={i+2,i})]
  · rw [sum_insert (by simp),sum_singleton,strip_diag,strip_diag]
    simp [show 4*(i+1)+6=4*i+10 by omega] <;> left <;> omega
  · intro j hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    rw [strip_diag,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp
theorem act_zero : red (act strip V0 (0,0)) =
    u2 1 * X^6 - u2 0 * X^6 := by
  rw [diag_act,tsum_eq_sum (s:={1,0})]
  · rw [sum_insert (by simp),sum_singleton,strip_diag,strip_diag]
    simp [sub_eq_add_neg]
  · intro j hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    rw [strip_diag,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp

theorem diag_main (i : ℕ) :
    (1-X^8)*u2 i = (1-X^4)*(1+X^2)*X^2*red (e₀ (i,i)) + X^2*red (act strip V0 (i,i)) := by
  have h := congrArg red (layer_step (i,i))
  have g := congrArg red Rq
  simp only [map_mul,map_add,map_pow,map_sub,map_one,redT] at h g
  unfold u2
  have h' : (1-X^2)^2 * (1-X^4) = (1-X^8:S₂) := by
    have h2 : (1-X^2:S₂)^2=1+X^4 := by rw [sub_sq,tm2];ring
    rw [h2];ring
  have g' : (red R)^2*(1-X^2)^2=1 := by rw [←mul_pow,g,one_pow]
  rw [←h']
  linear_combination (1-X^2)^2*h + ((1-X^4)*(1+X^2)*X^2*red (e₀ (i,i)) + X^2*red (act strip V0 (i,i)))*g'
theorem u2_main (i : ℕ) :
    (1-X^8)*u2 (i+1)= X^(4*i+12)*u2 (i+2) + X^(4*i+8)*u2 i := by
  rw [diag_main,act_pos]
  have h : e₀ (i+1,i+1)=0 := by simp [e₀,Prod.ext_iff]
  rw [h,map_zero,mul_zero,zero_add,mul_add,mul_comm (u2 _),mul_comm (u2 i),←mul_assoc,
    ←mul_assoc,←pow_add,←pow_add,show 2+(4*i+10)=4*i+12 by omega,show 2+(4*i+6)=4*i+8 by omega]
theorem u2_origin :
    (1-X^8)*u2 0 = (1-X^4)*(1+X^2)*X^2 + X^8*u2 1 - X^8*u2 0 := by
  rw [diag_main,act_zero,show e₀ (0,0)=1 by simp [e₀,Prod.ext_iff],map_one]
  ring

def cutAt {A : Type} [Semiring A] (d : ℕ) (f : PowerSeries A) : Prop :=
    ∀ m, d ≤ m → coeff m f = 0

theorem u2_vanish (P : S₂) (d : ℕ) (h0 : cutAt d (P*u2 0)) (h1 : cutAt d (P*u2 1))
    (i m : ℕ) (h : d+2 ≤ m+2*i) : coeff m (P*u2 i)=0 := by
  induction i using Nat.twoStepInduction generalizing m with
  | zero => exact h0 m (by omega)
  | one => exact h1 m (by omega)
  | more i ih ih' =>
    have e : X^(4*i+12)*(P*u2 (i+2)) =
        P*u2 (i+1) - X^8*(P*u2 (i+1)) - X^(4*i+8)*(P*u2 i) := by
      linear_combination -P*u2_main i
    rw [←coeff_X_pow_mul (P*u2 (i+2)) (4*i+12) m,e,map_sub,map_sub,
      coeff_X_pow_mul',coeff_X_pow_mul',if_pos (by omega),if_pos (by omega),
      ih' _ (by omega),ih' _ (by omega),ih _ (by omega),sub_zero,sub_zero]

theorem u2_backward (d : ℕ) (h : u2 d=0) (h' : u2 (d+1)=0) : u2 0=0 ∧ u2 1=0 := by
  induction d with
  | zero => exact ⟨h,h'⟩
  | succ d ih =>
    have e := u2_main d
    rw [h,h',mul_zero,mul_zero,zero_add] at e
    exact ih ((mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ X_ne_zero)) h

theorem u2_not_both (d : ℕ) : ¬(u2 d=0 ∧ u2 (d+1)=0) := by
  rintro ⟨h,h'⟩
  obtain ⟨h0,h1⟩ := u2_backward d h h'
  have e := u2_origin
  rw [h0,h1,mul_zero,mul_zero,add_zero,sub_zero] at e
  have eh : (1-X^4:S₂)≠0 := by intro hd;simpa using congrArg constantCoeff hd
  have ef : (1+X^2:S₂)≠0 := by intro hd;simpa using congrArg constantCoeff hd
  exact mul_ne_zero (mul_ne_zero eh ef) (pow_ne_zero _ X_ne_zero) e.symm

theorem u2_irrat (P : S₂) (hP : P ≠ 0) (d : ℕ)
    (h0 : cutAt d (P*u2 0)) (h1 : cutAt d (P*u2 1)) : False := by
  have hh (i : ℕ) (hi : d+2 ≤ 2*i) : u2 i=0 := by
    apply (mul_eq_zero.mp (show P*u2 i=0 from ?_)).resolve_left hP
    ext m
    rw [u2_vanish P d h0 h1 i m (by omega),map_zero]
  exact u2_not_both (d+2) ⟨hh _ (by omega),hh _ (by omega)⟩

section Poly
variable {A : Type} [CommRing A] {f g : PowerSeries A}
def poly (p : PowerSeries A) := ∃ d, cutAt d p
theorem poly_of_coe (p : Polynomial A) : poly (p : PowerSeries A) := by
  refine ⟨p.natDegree+1,fun m hm => ?_⟩
  rw [Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hm
theorem poly.coe (h : poly f) : ∃ p : Polynomial A, (p : PowerSeries A)=f := by
  obtain ⟨d,h⟩ := h
  refine ⟨trunc d f,?_⟩
  ext m
  rw [Polynomial.coeff_coe,coeff_trunc]
  split_ifs with hm
  · rfl
  · exact (h m (by omega)).symm
theorem poly_X : poly (X : PowerSeries A) := by
  simpa only [Polynomial.coe_X] using poly_of_coe (Polynomial.X (R:=A))
theorem poly_one : poly (1 : PowerSeries A) := by
  exact ⟨1,fun m hm => by rw [coeff_one,if_neg (by omega)]⟩
theorem poly.add (h : poly f) (k : poly g) : poly (f+g) := by
  obtain ⟨x,rfl⟩ := h.coe
  obtain ⟨y,rfl⟩ := k.coe
  simpa only [Polynomial.coe_add] using poly_of_coe (x+y)
theorem poly.sub (h : poly f) (k : poly g) : poly (f-g) := by
  obtain ⟨x,rfl⟩ := h.coe
  obtain ⟨y,rfl⟩ := k.coe
  simpa only [Polynomial.coe_sub] using poly_of_coe (x-y)
theorem poly.mul (h : poly f) (k : poly g) : poly (f*g) := by
  obtain ⟨x,rfl⟩ := h.coe
  obtain ⟨y,rfl⟩ := k.coe
  simpa only [Polynomial.coe_mul] using poly_of_coe (x*y)
theorem poly.pow (h : poly f) (n : ℕ) : poly (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact poly_one
  | succ n ih => rw [pow_succ];exact ih.mul h
theorem poly.unshift (n : ℕ) (h : poly (X^n*f)) : poly f := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun m hm => by rw [←coeff_X_pow_mul f n m];exact h _ (by omega)⟩
end Poly

theorem u2_norat (P : S₂) (hP : P ≠ 0) (hp : poly P) (h0 : poly (P*u2 0)) : False := by
  have h1 : poly (P*u2 1) := by
    apply poly.unshift 8
    rw [show X^8*(P*u2 1)=P*u2 0 - P*((1-X^4)*(1+X^2)*X^2) by
        linear_combination -P*u2_origin]
    exact h0.sub (hp.mul (((poly_one.sub (poly_X.pow 4)).mul (poly_one.add (poly_X.pow 2))).mul (poly_X.pow 2)))
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  exact u2_irrat P hP (max a b) (fun m h => ha m (by omega)) (fun m h => hb m (by omega))

/- The counting series in the uniformizing variable, and its parity obstruction. -/

def Hser : S := ∑' j, (OMA.S_oeis_a053617.a j : S)*(Z^2)^j
theorem H_eq : Hser=WF Z 0 0 := (walk_sum zdiv).tsum_eq

theorem H_origin :
    (1+T^2)*Hser = (1+T^2)^2 + T^4*V0 (0,0) := by
  rw [H_eq,V_origin]
  have e : Z^2*(1+T^2)^2=T^2 := by rw [←mul_pow,← Tg]
  change (1+T^2)*((1+T^2) + (Z^2*(1+T^2)*T^2)*V0 (0,0))=_
  linear_combination T^2*V0 (0,0)*e

theorem H_irrational (P : S₂) (hne : P ≠ 0) (hp : poly P) : ¬poly (P*red Hser) := by
  intro h
  have e := congrArg red H_origin
  simp only [map_add,map_pow,map_one,map_mul,redT] at e
  apply u2_norat P hne hp
  apply poly.unshift 4
  rw [show X^4*(P*u2 0)=(1+X^2)*(P*red Hser)-P*(1+X^2)^2 by
    unfold u2
    linear_combination -P*e]
  have k : poly (1+X^2:S₂) := poly_one.add (poly_X.pow 2)
  exact (k.mul h).sub (hp.mul (k.pow 2))

theorem parity_nonrational (p q : Polynomial (ZMod 2)) (hp : p≠0) :
    (p : S₂) * red (∑' j, (OMA.S_oeis_a053617.a j : S)*(Z^2)^j) ≠ (q : S₂) := by
  intro h
  have hn : (p:S₂) ≠ 0 := by
    intro he
    apply hp
    ext n
    simpa using congrArg (coeff n) he
  apply H_irrational p hn (poly_of_coe p)
  unfold Hser
  rw [h]
  exact poly_of_coe q

theorem tail_dvd (i n : ℕ) (h : X^n ∣ X^(4*i+8)*u2 i) (j : ℕ) (hj : i ≤ j) :
    X^n ∣ u2 (j+1) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have ih' := ih ((pow_dvd_pow _ (Nat.le_succ n)).trans h)
    have e : u2 (j+1)=X^8*u2 (j+1) + X^(4*j+12)*u2 (j+2) + X^(4*j+8)*u2 j := by
      linear_combination u2_main j
    have aux (a b : ℕ) (ha : 1 ≤ a) (hb : i ≤ b) : X^(n+1) ∣ X^a*u2 (b+1) := by
      rw [add_comm n,pow_add]
      exact mul_dvd_mul (pow_dvd_pow X ha) (ih' b hb)
    rw [e]
    refine dvd_add (dvd_add (aux _ j (by omega) hj) (aux _ (j+1) (by omega) (by omega))) ?_
    by_cases he : j=i
    · rwa [he]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      exact aux _ k (by omega) (by omega)
theorem u2_ne (i : ℕ) : u2 i ≠ 0 := by
  intro h
  apply u2_not_both i
  refine ⟨h,?_⟩
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (tail_dvd i (n+1) (by rw [h,mul_zero];exact dvd_zero _) i le_rfl) n (by omega)
theorem u2_multiple (i : ℕ) : X^(4*i+8)*u2 i ∣ u2 (i+1) := by
  let f := X^(4*i+8)*u2 i
  have hu : IsUnit f.divXPowOrder := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,
      Ne,constantCoeff_divXPowOrder_eq_zero_iff]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (u2_ne i)
  obtain ⟨x,hx⟩ := tail_dvd i f.order.toNat X_pow_order_dvd i le_rfl
  obtain ⟨y,hy⟩ := hu.dvd (a:=x)
  exact ⟨y,by rw [hx,hy,←mul_assoc,X_pow_order_mul_divXPowOrder]⟩

def rr (i : ℕ) : S₂ := X^(4*i+8)*(u2_multiple i).choose
theorem rr_dvd (i : ℕ) : X^(4*i+8) ∣ rr i := dvd_mul_right _ _
theorem rr_u2 (i : ℕ) : u2 (i+1)=rr i*u2 i := by
  unfold rr
  rw [show X^(4*i+8)*(u2_multiple i).choose*u2 i =
    X^(4*i+8)*u2 i*(u2_multiple i).choose by ring]
  exact (u2_multiple i).choose_spec
theorem rr_ne (i : ℕ) : rr i ≠ 0 := fun h => u2_ne (i+1) (by rw [rr_u2,h,zero_mul])
def shiftD : S₂ := 1-X^8
theorem rr_rec (i : ℕ) :
    rr i * (shiftD-X^(4*i+8)*X^4*rr (i+1))=X^(4*i+8) := by
  apply mul_right_cancel₀ (u2_ne i)
  have e := u2_main i
  rw [rr_u2 (i+1),rr_u2 i,show 4*i+12=4*i+8+4 by omega,pow_add] at e
  unfold shiftD
  linear_combination e

section Bounds
variable {a b c d : ℕ} {f g : S₂}
theorem cut_le (h : cutAt a f) (h' : a ≤ b) : cutAt b f :=
  fun i hi => h _ (h'.trans hi)
theorem cut_add (h : cutAt a f) (k : cutAt a g) : cutAt a (f+g) := by
  intro i hi
  rw [map_add,h _ hi,k _ hi,add_zero]
theorem cut_sub (h : cutAt a f) (k : cutAt a g) : cutAt a (f-g) := by
  intro i hi
  rw [map_sub,h _ hi,k _ hi,sub_zero]
theorem cut_shift (h : cutAt a f) (b : ℕ) : cutAt (a+b) (X^b*f) := by
  intro i hi
  rw [coeff_X_pow_mul',if_pos (by omega),h _ (by omega)]
theorem cut_D (h : cutAt a f) : cutAt (a+8) (shiftD*f) := by
  rw [shiftD,sub_mul,one_mul]
  exact cut_sub (cut_le h (by omega)) (cut_shift h 8)
theorem cut_kill (h : cutAt d f) (ha : X^d ∣ f) : f=0 := by
  ext i
  rw [map_zero]
  by_cases hi : i < d
  · exact X_pow_dvd_iff.mp ha i hi
  · exact h i (by omega)
end Bounds

theorem quad_shift {i : ℕ} {f g k : S₂} (h : f+g*rr i+k*(rr i)^2=0) :
    X^(2*(4*i+8)+4)*(g*rr (i+1)-X^4*f*(rr (i+1))^2) =
    shiftD*(shiftD*f)+X^(4*i+8)*(shiftD*g)+X^(2*(4*i+8))*k := by
  let t : S₂ := X^(4*i+8)
  let D := shiftD-t*X^4*rr (i+1)
  have hD : rr i*D=t := rr_rec i
  have h₁ : D^2*f+t*(D*g)+t^2*k=0 := by
    rw [←hD]
    linear_combination D^2*h
  rw [pow_add,pow_mul',show (X^(4*i+8):S₂)=t by rfl]
  unfold D at h₁
  have h₂ : (2:S₂)*(shiftD*t*X^4*rr (i+1)*f)=0 := by rw [tm2,zero_mul]
  linear_combination -h₁ - h₂

theorem quad_drop (d i : ℕ) (f g k : S₂)
    (hf : cutAt d f) (hg : cutAt d g) (hk : cutAt (d+4) k)
    (h : f+g*rr i+k*(rr i)^2=0) : f=0 ∧ g=0 ∧ k=0 := by
  by_cases hi : d ≤ i
  · have hr : X^d ∣ rr i := (pow_dvd_pow _ (by omega : d ≤ 4*i+8)).trans (rr_dvd i)
    have hf' : f=0 := by
      apply cut_kill hf
      rw [show f= -(g*rr i+k*rr i^2) by linear_combination h]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right
        (hr.trans (dvd_pow_self _ (by decide : (2:ℕ)≠0))) _))
    have e : g+k*rr i=0 := by
      apply mul_right_cancel₀ (rr_ne i)
      rw [hf'] at h
      linear_combination h
    have hg' : g=0 := by
      apply cut_kill hg
      rw [eq_neg_of_add_eq_zero_left e]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hr _)
    rw [hg',zero_add] at e
    exact ⟨hf',hg',(mul_eq_zero.mp e).resolve_right (rr_ne i)⟩
  · let a := g*rr (i+1)-X^4*f*rr (i+1)^2
    have ha : cutAt d a := by
      have hh : cutAt (d+(2*(4*i+8)+4)) (X^(2*(4*i+8)+4)*a) := by
        unfold a
        rw [quad_shift h]
        exact cut_add (cut_add (cut_le (cut_D (cut_D hf)) (by omega))
          (cut_le (cut_shift (cut_D hg) _) (by omega))) (cut_le (cut_shift hk _) (by omega))
      intro m hm
      rw [←coeff_X_pow_mul a (2*(4*i+8)+4) m]
      exact hh _ (by omega)
    obtain ⟨_,ng,nf⟩ := quad_drop d (i+1) a (-g) (X^4*f) ha (by
      intro m hm;rw [map_neg,hg _ hm,neg_zero]) (cut_shift hf 4) (by unfold a;ring)
    have hf' := (mul_eq_zero.mp nf).resolve_left (pow_ne_zero _ X_ne_zero)
    have hg' := neg_eq_zero.mp ng
    rw [hf',hg',zero_mul,zero_add,zero_add] at h
    exact ⟨hf',hg',(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (rr_ne i))⟩
termination_by d-i
decreasing_by omega

theorem quad_rr {f g k : S₂} (hf : poly f) (hg : poly g) (hk : poly k)
    (h : f+g*rr 0+k*rr 0^2=0) : f=0 ∧ g=0 ∧ k=0 := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  obtain ⟨c,hc⟩ := hk
  exact quad_drop (a+b+c) 0 f g k (cut_le ha (by omega)) (cut_le hb (by omega))
    (cut_le hc (by omega)) h

theorem H_red_frac :
    (red Hser-(1+X^2))*(1-X^8*rr 0) = X^6*(1-X^4) := by
  have e := congrArg red H_origin
  simp only [map_add,map_pow,map_mul,map_one,redT] at e
  have h := u2_origin
  rw [rr_u2 0] at h
  apply mul_left_cancel₀ (show (1+X^2:S₂)≠0 by intro e;simpa using congrArg constantCoeff e)
  change (1+X^2)*red Hser=(1+X^2)^2+X^4*u2 0 at e
  linear_combination (1-X^8*rr 0)*e+X^4*h

theorem quad_mod_two {f g k : S₂} (hf : poly f) (hg : poly g) (hk : poly k)
    (h : f + g*red Hser + k*(red Hser)^2=0) : f=0 ∧ g=0 ∧ k=0 := by
  let l : S₂ := 1+X^2
  let a : S₂ := X^6*(1-X^4)
  let b : S₂ := X^8
  let v := red Hser-l
  let F := f+g*l+k*l^2
  let G := g+2*k*l
  have hl : poly l := poly_one.add (poly_X.pow 2)
  have ha : poly a := (poly_X.pow 6).mul (poly_one.sub (poly_X.pow 4))
  have hb : poly b := poly_X.pow 8
  have hF : poly F := (hf.add (hg.mul hl)).add (hk.mul (hl.pow 2))
  have hG : poly G := by unfold G;rw [tm2,zero_mul,zero_mul,add_zero];exact hg
  have he : F + G*v+k*v^2=0 := by
    unfold F G v;linear_combination h
  have ha' : v*(1-b*rr 0)=a := H_red_frac
  have he' : (F+G*a+k*a^2) + (0-(F+F+G*a)*b)*rr 0 + F*b^2*rr 0^2=0 := by
    rw [←ha']
    linear_combination (1-b*rr 0)^2*he
  have hz : poly (0:S₂) := by simpa only [sub_self] using (poly_one (A:=ZMod 2)).sub poly_one
  obtain ⟨h₁,h₂,h₃⟩ := quad_rr ((hF.add (hG.mul ha)).add (hk.mul (ha.pow 2)))
    (hz.sub (((hF.add hF).add (hG.mul ha)).mul hb)) (hF.mul (hb.pow 2)) he'
  have a_ne : a ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (by intro t;simpa using congrArg constantCoeff t)
  have b_ne : b ≠ 0 := pow_ne_zero _ X_ne_zero
  have F0 := (mul_eq_zero.mp h₃).resolve_right (pow_ne_zero _ b_ne)
  rw [F0,zero_add,zero_add,zero_sub,neg_eq_zero] at h₂
  have G0 := (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right b_ne)).resolve_right a_ne
  rw [F0,G0,zero_mul,zero_add,zero_add] at h₁
  have k0 := (mul_eq_zero.mp h₁).resolve_right (pow_ne_zero 2 a_ne)
  have g0 : g=0 := by simpa [G,k0] using G0
  exact ⟨by simpa [F,g0,k0] using F0,g0,k0⟩

theorem red_poly {f : S} (h : poly f) : poly (red f) := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,fun m hm => ?_⟩
  rw [red,coeff_map,h _ hm,map_zero]

theorem poly_half {f : S} (h : poly f) (he : red f=0) :
    ∃ p : S, poly p ∧ f=2*p := by
  have h' (m : ℕ) : (2:ℤ) ∣ coeff m f := by
    have e := congrArg (coeff m) he
    rw [red,coeff_map,map_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    exact e
  choose b hb using h'
  refine ⟨PowerSeries.mk b,?_,?_⟩
  · obtain ⟨d,h⟩ := h
    refine ⟨d,fun m hm => ?_⟩
    rw [coeff_mk];have := hb m; rw [h _ hm] at this;omega
  · ext m
    rw [two_mul,map_add,coeff_mk,hb, two_mul]

theorem quad_coeff (n : ℕ) (f g k : S) (hf : poly f) (hg : poly g) (hk : poly k)
    (h : f + g*Hser + k*Hser^2=0) : coeff n f=0 ∧ coeff n g=0 ∧ coeff n k=0 := by
  by_cases hn : coeff n f=0 ∧ coeff n g=0 ∧ coeff n k=0
  · exact hn
  have h' := congrArg red h
  simp only [map_add,map_mul,map_pow,map_zero] at h'
  obtain ⟨af,ag,ak⟩ := quad_mod_two (red_poly hf) (red_poly hg) (red_poly hk) h'
  obtain ⟨p,hp,rfl⟩ := poly_half hf af
  obtain ⟨q,hq,rfl⟩ := poly_half hg ag
  obtain ⟨r,hr,rfl⟩ := poly_half hk ak
  have h2 : (2:S)≠0 := by intro e;rw [show (2:S)=1+1 by norm_num] at e; simpa using congrArg constantCoeff e
  have t : p+q*Hser+r*Hser^2=0 := by
    apply mul_left_cancel₀ h2
    linear_combination h
  obtain ⟨ep,eq,er⟩ := quad_coeff n p q r hp hq hr t
  simp [two_mul,ep,eq,er]
termination_by (coeff n f).natAbs+(coeff n g).natAbs+(coeff n k).natAbs
decreasing_by
  subst_vars
  simp only [two_mul,map_add] at hn ⊢
  omega

theorem no_quadratic {f g k : S} (hf : poly f) (hg : poly g) (hk : poly k)
    (h : f + g*Hser + k*Hser^2=0) : f=0 ∧ g=0 ∧ k=0 := by
  have e := fun n => quad_coeff n f g k hf hg hk h
  exact ⟨by ext i; rw [map_zero];exact (e i).1,by ext i; rw [map_zero];exact (e i).2.1,
    by ext i; rw [map_zero];exact (e i).2.2⟩

/- Arithmetic argument. Use integral Hankel determinants for the Euler
   derivatives. A sufficiently large determinant has to vanish, and the
   resulting differential system would force an excluded algebraic relation. -/

namespace Arithmetic
open Matrix
abbrev PS := PowerSeries ℚ
abbrev CS := PowerSeries ℂ

section Kronecker
variable {F : Type} [Field F] (u : ℕ → F)
def hank (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of (fun i j => u (i.val+j.val))
def combo {n : ℕ} (v : Fin n → F) (k : ℕ) := ∑ i, u (k+i.val)*v i

theorem combo_zero {n m : ℕ} (v : Fin (n+1) → F) (x : Fin (m+1) → F)
    (hx : (hank u (m+1)).mulVec x=0) (k : ℕ) (hk : n+k ≤ m) :
    ∑ j, combo u v (k+j.val)*x j=0 := by
  have hh (i : Fin (n+1)) : ∑ j, u (k+j.val+i.val)*x j=0 := by
    have h := congrFun hx ⟨k+i.val,by omega⟩
    simp only [mulVec_apply,hank,dotProduct,Matrix.row,of_apply,Pi.zero_apply] at h
    simpa only [add_right_comm k i.val] using h
  unfold combo
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  exact sum_eq_zero fun i _ => by
    simp_rw [mul_right_comm (u _) (v i)]
    rw [←sum_mul,hh,zero_mul]

theorem hank_grow {n m : ℕ} (h : (hank u n).det ≠ 0) (hn : n ≤ m)
    (v : Fin (n+1) → F) (hz : ∀ j < m, combo u v j=0)
    (he : combo u v m ≠ 0) : (hank u (m+1)).det ≠ 0 := by
  rw [Ne,←Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨x,hx,hx'⟩
  have hi (k : ℕ) (hk : n+k ≤ m) (i : Fin (m+1)) (hki : k+i.val=m) : x i=0 := by
    induction k using Nat.strong_induction_on generalizing i with
    | h k ih =>
      have t := combo_zero u v x hx' k hk
      rw [sum_eq_single_of_mem i (mem_univ _),hki] at t
      · exact (mul_eq_zero.mp t).resolve_left he
      intro j _ hji
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hj|hj
      · rw [hz _ (by omega),zero_mul]
      · rw [ih (m-j.val) (by omega) (by omega) j (by omega),mul_zero]
  let e : Fin n → Fin (m+1) := Fin.castLE (by omega)
  have hp : (hank u n).mulVec (x ∘ e) = 0 := by
    funext i
    refine Eq.trans ?_ (congrFun hx' (e i))
    apply Fintype.sum_of_injective e (Fin.castLE_injective _)
    · intro j hj
      have hnj : n ≤ j.val := by
        by_contra! hh
        exact hj ⟨⟨j.val,hh⟩,rfl⟩
      rw [hi (m-j.val) (by omega) j (by omega),mul_zero]
    · exact fun _ => rfl
  have hm := Matrix.mulVec_injective_of_det_ne_zero h (hp.trans (mulVec_zero _).symm)
  apply hx
  funext i
  by_cases hh : i.val < n
  · exact congrFun hm ⟨i.val,hh⟩
  · exact hi (m-i.val) (by omega) i (by omega)

theorem hank_recur (N : ℕ) (h : ∀ n ≥ N, (hank u n).det=0) :
    ∃ (n : ℕ) (v : Fin (n+1) → F), v ≠ 0 ∧ ∀ k, combo u v k=0 := by
  let n := Nat.findGreatest (fun j => (hank u j).det ≠ 0) N
  have hn : (hank u n).det ≠ 0 :=
    Nat.findGreatest_spec (P:=fun j => (hank u j).det ≠ 0) (Nat.zero_le N) (show (hank u 0).det≠0 by rw [det_fin_zero];exact one_ne_zero)
  have hh (m : ℕ) (hm : n < m) : (hank u m).det=0 := by
    rcases le_or_gt N m with hl|hl
    · exact h _ hl
    exact not_not.mp (Nat.findGreatest_is_greatest hm hl.le)
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hh (n+1) (by omega))
  refine ⟨n,v,hv,?_⟩
  by_contra! hq
  let k := Nat.find hq
  have hk : combo u v k≠0 := Nat.find_spec hq
  have hk' : ∀ j < k, combo u v j=0 := fun j hj => not_not.mp (Nat.find_min hq hj)
  have hk'' : n ≤ k := by
    by_contra! h'
    exact hk (congrFun he ⟨k,by omega⟩)
  exact hank_grow u hn hk'' v hk' hk (hh (k+1) (by omega))

def seqOf (f : PowerSeries F) (j : ℕ) := coeff j f

theorem hank_rational (f : PowerSeries F) (N : ℕ)
    (h : ∀ n ≥ N, (hank (seqOf f) n).det=0) :
    ∃ p : PowerSeries F, p≠0 ∧ poly p ∧ poly (p*f) := by
  obtain ⟨n,v,hv,he⟩ := hank_recur _ N h
  let p := ∑ i : Fin (n+1), PowerSeries.C (v i)*X^(n-i.val)
  have e (m : ℕ) : coeff m p= ∑ i : Fin (n+1), v i * if m=n-i.val then 1 else 0 := by
    simp only [p,map_sum,coeff_C_mul,coeff_X_pow]
  refine ⟨p,?_,⟨n+1,?_⟩,⟨n,?_⟩⟩
  · intro ep
    apply hv
    funext i
    have hi := e (n-i.val)
    rw [ep,map_zero,sum_eq_single_of_mem i (mem_univ _),if_pos rfl,mul_one] at hi
    · exact hi.symm
    intro j _ hj
    rw [if_neg (by omega),mul_zero]
  · intro m hm
    rw [e];exact sum_eq_zero fun i _ => by rw [if_neg (by omega),mul_zero]
  · intro m hm
    simp only [p,sum_mul,map_sum,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    refine Eq.trans ?_ (he (m-n))
    apply sum_congr rfl
    intro i _
    rw [if_pos (by omega),show m-(n-i.val)=m-n+i.val by omega,mul_comm]
    rfl
end Kronecker

section FilterMatrix
variable {F : Type} [Field F] (b u : ℕ → F)
def feed (n : ℕ) := ∑ j ∈ range (n+1), b (n-j)*u j
theorem feed_eq (a c : PowerSeries F) (n : ℕ) :
    feed (seqOf a) (seqOf c) n = seqOf (a*c) n := by
  rw [show a*c=c*a by ring,seqOf,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i c * coeff j a)]
  exact sum_congr rfl (fun j _ => mul_comm _ _)

theorem feed_zero : feed b u 0=b 0*u 0 := by simp [feed]
theorem feed_next (n : ℕ) :
    feed b u (n+1)=b (n+1)*u 0+feed b (fun j => u (j+1)) n := by
  simp only [feed,Finset.sum_range_succ' (n:=n+1),Nat.sub_zero,Nat.add_sub_add_right,add_comm _ (b (n+1)*u 0)]
theorem feed_add (v : ℕ → F) (n : ℕ) :
    feed b (fun i => u i + v i) n = feed b u n + feed b v n := by
  simp only [feed,mul_add,sum_add_distrib]
theorem feed_scale (t : F) (n : ℕ) :
    feed b (fun j => t*u j) n=t*feed b u n := by
  simp only [feed,mul_sum,mul_left_comm t]
def both (i j : ℕ) := feed b (fun k => feed b (fun l => u (l+k)) i) j
theorem both_start (j : ℕ) : both b u 0 j=b 0*feed b u j := by
  simp only [both,feed_zero,zero_add,feed_scale]
theorem both_next (i j : ℕ) : both b u (i+1) j =
    b (i+1)*feed b u j + (both b u i (j+1)-b (j+1)*feed b u i) := by
  unfold both
  rw [feed_next b _ j]
  simp only [Nat.add_zero,add_sub_cancel_left]
  simp only [feed_next b _ i,zero_add,add_zero,feed_add,feed_scale]
  simp only [show ∀ l k : ℕ, l+1+k=l+(k+1) by intros;omega]
def low (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j.val ≤ i.val then b (i.val-j.val) else 0
theorem low_det (n : ℕ) : (low b n).det = b 0 ^ n := by
  have h : (low b n).IsLowerTriangular := by
    intro i j hij
    exact if_neg (not_le.mpr (show i.val < j.val from hij))
  rw [det_of_lowerTriangular _ h]
  simp [low]

theorem low_apply (n : ℕ) (i : Fin n) : ∑ j : Fin n, low b n i j*u j.val = feed b u i.val := by
  rw [show ∑ j : Fin n, low b n i j*u j.val =
    ∑ j ∈ range n, (if j ≤ i.val then b (i.val-j) else 0)*u j from
    Fin.sum_univ_eq_sum_range (fun j => (if j ≤ i.val then b (i.val-j) else 0)*u j) n]
  symm
  refine sum_subset_zero_on_sdiff (range_mono i.isLt) ?_ ?_
  · intro j hj
    rw [if_neg (show ¬j ≤ i.val from fun h => (mem_sdiff.mp hj).2 (mem_range.mpr (by omega))),zero_mul]
  · intro j hj
    rw [if_pos (show j ≤ i.val from Nat.le_of_lt_succ (mem_range.mp hj))]
theorem both_entry (n : ℕ) (i j : Fin n) :
    (low b n * hank u n * (low b n)ᵀ) i j=both b u i.val j.val := by
  rw [Matrix.mul_apply,both,←low_apply b _ n]
  apply sum_congr rfl
  intro k _
  rw [transpose_apply,mul_comm,Matrix.mul_apply,←low_apply b _ n]
  rfl
end FilterMatrix

def toQ : S →+* PS := PowerSeries.map (Int.castRingHom ℚ)

theorem seqQ (b : S) (i : ℕ) : seqOf (toQ b) i=(↑(coeff i b : ℤ):ℚ) := by
  rw [seqOf,toQ,coeff_map];rfl

theorem both_integral {a b : S} {f : PS} (he : toQ b * f=toQ a) (i j : ℕ) :
    ∃ z : ℤ, both (seqOf (toQ b)) (seqOf f) i j=(z:ℚ) := by
  induction i generalizing j with
  | zero =>
    refine ⟨coeff 0 b*coeff j a,?_⟩
    rw [both_start,feed_eq,he,seqQ,seqQ,Int.cast_mul]
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih (j+1)
    refine ⟨coeff (i+1) b * coeff j a + (z - coeff (j+1) b * coeff i a),?_⟩
    rw [both_next,hz,feed_eq,feed_eq,he,seqQ,seqQ,seqQ,seqQ]
    push_cast
    rfl

theorem hank_large {a b : S} {f : PS} (he : toQ b*f=toQ a) (hb : coeff 0 b ≠ 0)
    (n : ℕ) (hn : (hank (seqOf f) n).det≠0) :
    1 ≤ (‖(↑(coeff 0 b : ℤ):ℚ)‖^2)^n*‖(hank (seqOf f) n).det‖ := by
  choose z hz using both_integral he
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => z i.val j.val
  have em : low (seqOf (toQ b)) n*hank (seqOf f) n*(low (seqOf (toQ b)) n)ᵀ =
      M.map (fun i => (i:ℚ)) := by
    ext i j
    rw [both_entry,hz];rfl
  have e := congrArg Matrix.det em
  rw [det_mul,det_mul,det_transpose,low_det,←Int.cast_det,seqQ] at e
  have h : (↑(coeff 0 b : ℤ):ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hh : (M.det:ℚ)≠0 := e ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero n h) hn) (pow_ne_zero n h)
  have h' : 1 ≤ ‖(M.det:ℚ)‖ := by
    rw [←Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast,←Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hh)
  rw [←e,norm_mul,norm_mul,norm_pow] at h'
  rw [pow_right_comm,pow_two]
  convert h' using 1
  ring

theorem det_small {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i j, ‖M i j‖ ≤ B) : ‖M.det‖ ≤ (n*B)^n := by
  rw [det_apply']
  apply (norm_sum_le _ _).trans
  have he (σ : Equiv.Perm (Fin n)) : ‖((↑(Equiv.Perm.sign σ) : ℤ):ℚ) * ∏ i, M (σ i) i‖ ≤ B^n := by
    have hs : ‖((↑(Equiv.Perm.sign σ) : ℤ):ℚ)‖=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
    rw [norm_mul,hs,one_mul,norm_prod]
    apply (prod_le_prod (g:=fun _ => B) (fun _ _ => norm_nonneg _) (fun i _ => hm (σ i) i)).trans
    simp
  apply (sum_le_sum (fun i _ => he i)).trans
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow n) (by positivity)

def shield (a n : ℕ) (p : PS) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i.val < a then (if i=j then 1 else 0) else low (seqOf p) n i j

theorem shield_det {a n : ℕ} (ha : a ≤ n) (p : PS) :
    (shield a n p).det=(coeff 0 p)^(n-a) := by
  have h : (shield a n p).IsLowerTriangular := by
    intro i j hij
    have hh : i.val < j.val := hij
    simp [shield,low,not_le.mpr (show i < j from hh),show i ≠ j by omega]
  rw [det_of_lowerTriangular _ h]
  simp only [shield,of_apply,low,le_refl,↓reduceIte,Nat.sub_self,seqOf]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < a then 1 else coeff 0 p),
    ←Nat.add_sub_of_le ha,prod_range_add]
  simp only [show ∀ i : ℕ, ¬a+i < a by omega,↓reduceIte,prod_const,card_range]
  rw [prod_eq_one (fun i hi => if_pos (mem_range.mp hi)),one_mul,Nat.add_sub_cancel_left]

theorem shield_low {a n : ℕ} (p f : PS) (i j : Fin n) (hi : i.val < a) :
    (shield a n p*hank (seqOf f) n) i j=coeff (i.val+j.val) f := by
  simp [Matrix.mul_apply,shield,hi,hank,seqOf]

theorem shield_high {a n : ℕ} (p f : PS) (hp : cutAt (a+1) p)
    (i j : Fin n) (hi : a ≤ i.val) :
    (shield a n p*hank (seqOf f) n) i j=coeff (i.val+j.val) (p*f) := by
  have e : (shield a n p*hank (seqOf f) n) i j =
      feed (seqOf p) (fun k => seqOf f (k+j.val)) i.val := by
    rw [Matrix.mul_apply,←low_apply _ _ n]
    simp only [shield,of_apply,if_neg (not_lt.mpr hi),hank]
  rw [e,show coeff (i.val+j.val) (p*f)=feed (seqOf p) (seqOf f) (i.val+j.val)
    from (feed_eq _ _ _).symm,feed,feed]
  rw [show i.val+j.val+1=j.val+(i.val+1) by omega,sum_range_add _ j.val]
  have h0 : (∑ k ∈ range j.val, seqOf p (j.val+(i.val+1)-1-k)*seqOf f k)=0 := by
    apply sum_eq_zero
    intro k hk
    simp only [mem_range] at hk
    rw [seqOf,hp _ (by omega),zero_mul]
  rw [show j.val+(i.val+1)-1=i.val+j.val by omega] at h0
  rw [h0,zero_add]
  apply sum_congr rfl
  intro k hk
  rw [show i.val+j.val-(j.val+k)=i.val-k by omega,add_comm k]

theorem shield_use {a n : ℕ} (ha : 2*a ≤ n) (p f : PS) (hp : cutAt (a+1) p)
    (B D E : ℝ) (hb : 0 ≤ B) (hd : 0 ≤ D) (he : 1 ≤ E)
    (hE : E^2 ≤ ‖coeff 0 p‖)
    (hl : ∀ i < 2*n, ‖coeff i f‖ ≤ B)
    (hh : ∀ i, a ≤ i → i < 2*n → ‖coeff i (p*f)‖ ≤ B)
    (hd' : 1 ≤ D^n * ‖(hank (seqOf f) n).det‖) : E^n ≤ (D*(n*B))^n := by
  have he0 : 0 ≤ E := by linarith
  have h : E^n ≤ ‖(shield a n p).det‖ := by
    rw [shield_det (by omega),norm_pow]
    calc E^n ≤ E^(2*(n-a)) := pow_le_pow_right₀ he (by omega)
      _ = (E^2)^(n-a) := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hE _
  have h' : ‖(shield a n p*hank (seqOf f) n).det‖ ≤ (n*B)^n := by
    apply det_small _ _ hb
    intro i j
    rcases lt_or_ge i.val a with hi|hi
    · rw [shield_low _ _ _ _ hi];exact hl _ (by omega)
    · rw [shield_high _ _ hp _ _ hi];exact hh _ (by omega) (by omega)
  rw [det_mul,norm_mul] at h'
  rw [mul_pow]
  calc E^n ≤ E^n * (D^n * ‖(hank (seqOf f) n).det‖) := le_mul_of_one_le_right (by positivity) hd'
    _ = D^n*(E^n*‖(hank (seqOf f) n).det‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans h') (by positivity)

theorem pow2_sq (n : ℕ) (hn : 4 ≤ n) : (n:ℝ)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℝ),Nat.cast_succ]
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

def fracInt (f : PS) := ∃ a b : S, coeff 0 b ≠ 0 ∧ toQ b*f=toQ a

theorem determinant_test {K : ℕ} (hK : 0 < K) {c : ℝ} (hc : 1 < c) (hc' : c^(12*K) ≤ 2)
    (f : PS) (ha : fracInt f) (B : ℝ) (hB : 0 ≤ B)
    (hl : ∀ i, ‖coeff i f‖ ≤ B*c^i)
    (r₀ : ℕ) (hyp : ∀ r ≥ r₀, ∃ p : PS, cutAt (K*r+1) p ∧
      ((4:ℝ)^r)^2 ≤ ‖coeff 0 p‖ ∧ ∀ i ≥ K*r, ‖coeff i (p*f)‖ ≤ B*c^(i+K*r)) :
    ∃ p : PS, p≠0 ∧ poly p ∧ poly (p*f) := by
  obtain ⟨u,v,hv,e⟩ := ha
  let D := ‖(↑(coeff 0 v : ℤ):ℚ)‖^2
  have hd : 0 ≤ D := by unfold D;positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (D*4*K*B)
  apply hank_rational f ((4+r₀+L)*(2*K))
  intro n hn
  by_contra hh
  let r := n/(2*K)
  have hr : 4+r₀+L ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < 2*K)).mpr hn
  have hr' : 2*(K*r) ≤ n := by rw [←mul_assoc];exact Nat.mul_div_le _ _
  have hn' : n ≤ 4*K*r := by
    have h : n < 2*K*(r+1) := Nat.lt_mul_div_succ n (by omega)
    nlinarith
  have hn0 : n ≠ 0 := by nlinarith
  obtain ⟨p,hp,he,hh'⟩ := hyp r (by omega)
  have hD := hank_large e hv n hh
  have hh'' := shield_use hr' p f hp (B*c^(3*n)) D (4^r) (by positivity) hd
    (one_le_pow₀ (by norm_num)) he (fun i hi =>
      (hl i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.le (by omega)) hB))
    (fun i hi hi' => (hh' i hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hc.le (by omega)) hB)) hD
  have hf : D*(n*(B*c^(3*n))) < 4^r := by
    have hc3 : c^(3*n) ≤ 2^r := by
      calc
        _ ≤ c^((12*K)*r) := pow_le_pow_right₀ hc.le (by nlinarith)
        _ ≤ _ := by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) hc' _
    have hrB : D*4*K*B < (r:ℝ) := hL.trans_le (by exact_mod_cast show L ≤ r by omega)
    have hnr : (n:ℝ) ≤ 4*K*r := by exact_mod_cast hn'
    calc
      _ = (D*n*B)*c^(3*n) := by ring
      _ ≤ (D*4*K*B*r)*2^r := mul_le_mul (by
        convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr hd) hB using 1
        ring) hc3 (by positivity) (by positivity)
      _ < ((r:ℝ)^2)*2^r := by
        rw [pow_two];gcongr <;> first | exact hrB | exact_mod_cast (show 0 < r by omega)
      _ ≤ (2:ℝ)^r*2^r := by gcongr;exact pow2_sq _ (by omega)
      _ = _ := by rw [←mul_pow];norm_num
  exact (not_lt_of_ge hh'') (pow_lt_pow_left₀ hf (by positivity) hn0)

section Powers
variable {F : Type} [CommRing F]
def eul (p : PowerSeries F) := X * derivative F p
theorem eul_coeff (p : PowerSeries F) (n : ℕ) :
    coeff n (eul p) = (n:F)*coeff n p := by
  cases n with
  | zero => simp [eul]
  | succ n => rw [eul,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
theorem eul_mul (a b : PowerSeries F) :
    eul (a*b)=a*eul b+b*eul a := by
  simp only [eul,Derivation.leibniz,smul_eq_mul]
  ring
theorem eul_power (a b : PowerSeries F) (n : ℕ) :
    eul (a^(n+1)*b) = a^n*(a*eul b)+
      PowerSeries.C (↑(n+1):F)*(eul a*(a^n*b)) := by
  rw [eul_mul]
  simp only [eul,derivative_pow,Nat.add_sub_cancel,Nat.cast_succ,map_add,map_natCast,map_one]
  rw [pow_succ]
  ring
theorem eul_poly {p : PowerSeries F} (h : poly p) : poly (eul p) := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun i hi => by rw [eul_coeff,h _ hi,mul_zero]⟩
theorem pcut_mul {a b : PowerSeries F} {k l : ℕ} (ha : cutAt (k+1) a)
    (hb : cutAt (l+1) b) : cutAt (k+l+1) (a*b) := by
  intro m hm
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i+j=m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rcases le_or_gt (k+1) i with hi|hi
  · rw [ha i hi,zero_mul]
  · rw [hb j (by omega),mul_zero]
theorem pcut_pow {p : PowerSeries F} {k : ℕ} (h : cutAt (k+1) p) (r : ℕ) :
    cutAt (k*r+1) (p^r) := by
  induction r with
  | zero =>
    intro j hj;rw [pow_zero,coeff_one,if_neg (by omega)]
  | succ r ih =>
    rw [mul_add,mul_one,pow_succ]
    exact pcut_mul ih h
theorem poly_const (a : F) : poly (PowerSeries.C a) := by
  rw [←Polynomial.coe_C];exact poly_of_coe _
end Powers

def differential {ι : Type} [Fintype ι] (v : ι → PS) (Q : PS) (P : ι → ι → PS) :=
  Q ≠ 0 ∧ poly Q ∧ (∀ i j, poly (P i j)) ∧ ∀ i, Q*eul (v i)=∑ j, P i j*v j

def mass (d : ℕ) (p : PS) := ∑ j ∈ range d, ‖coeff j p‖
theorem mass_nn (d : ℕ) (p : PS) : 0 ≤ mass d p :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem filter_bound {d m : ℕ} {b f : PS} (hb : cutAt d b)
    (hd : d ≤ m+1) {A D : ℝ} (ha : 0 ≤ A)
    (h : ∀ j < d, A * ‖coeff (m-j) f‖ ≤ D) :
    A*‖coeff m (b*f)‖ ≤ mass d b * D := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i b * coeff j f)]
  rw [←sum_subset (range_mono hd) (fun i _ hi => by
    rw [hb _ (not_lt.mp (fun h => hi (mem_range.mpr h))),zero_mul])]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans
  rw [mul_sum,mass,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ (mem_range.mp hi)) (norm_nonneg _)

section Differential
variable [Fintype ι] {v : ι → PS} {Q : PS} {P : ι → ι → PS}

theorem diff_power (hs : differential v Q P) (n : ℕ) (i : ι) :
    eul (Q^(n+1)*v i)= (∑ j, P i j*(Q^n*v j))+
      PowerSeries.C (↑(n+1):ℚ)*(eul Q*(Q^n*v i)) := by
  rw [eul_power,hs.2.2.2,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem diff_est (hs : differential v Q P) {d : ℕ} (hc : cutAt d (eul Q))
    (hp : ∀ i j, cutAt d (P i j)) (n m : ℕ) (hd : d ≤ m+1) {A D : ℝ}
    (ha : 0 ≤ A) (h : ∀ i, ∀ j < d, A * ‖coeff (m-j) (Q^n*v i)‖ ≤ D) (i : ι) :
    A*((m:ℝ)*‖coeff m (Q^(n+1)*v i)‖) ≤
    ((∑ j, mass d (P i j))+(n+1)*mass d (eul Q))*D := by
  have e := congrArg (coeff m) (diff_power hs n i)
  rw [eul_coeff,map_add,map_sum,coeff_C_mul] at e
  have hcast (k : ℕ) : ‖(k:ℚ)‖=(k:ℝ) := by rw [←Rat.norm_cast_real];simp
  rw [←hcast m,←norm_mul,e]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha).trans
  rw [mul_add,add_mul,norm_mul,hcast (n+1),Nat.cast_add,Nat.cast_one]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun j _ => filter_bound (hp i j) hd ha (h j)
  · rw [mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (filter_bound hc hd ha (h i)) (by positivity)

theorem high_coeff (hs : differential v Q P) {d L u : ℕ} (hc : cutAt d (eul Q))
    (hp : ∀ i j, cutAt d (P i j)) (hd : d ≤ L) (hl : 0 < L) {c B W : ℝ}
    (hb : 0 ≤ B) (hc' : 1 ≤ c) (hw : 0 ≤ W)
    (hL : ∀ i, W*((∑ j, mass d (P i j))+mass d (eul Q)) ≤ (L:ℝ))
    (h0 : ∀ i m, ‖coeff m (Q^u*v i)‖ ≤ B*c^m)
    (r m : ℕ) (hm : L*(u+r) ≤ m) (i : ι) :
    W^r*‖coeff m (Q^(u+r)*v i)‖ ≤ B*c^m := by
  induction r generalizing m i with
  | zero => rw [pow_zero,one_mul];exact h0 _ _
  | succ r ih =>
    have hm' : L*(u+r)+L ≤ m := by simpa only [←Nat.add_assoc,Nat.mul_succ] using hm
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hc0 : 0 < c := by linarith
    have ht (l : ι) (j : ℕ) (hj : j < d) :
        W^r*‖coeff (m-j) (Q^(u+r)*v l)‖ ≤ B*c^m :=
      (ih _ (by omega) l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc' (by omega)) hb)
    have e := diff_est hs hc hp (u+r) m (by omega) (by positivity : 0 ≤ W^r) ht i
    let z := ∑ j, mass d (P i j)
    have hz : 0 ≤ z := sum_nonneg fun _ _ => mass_nn _ _
    have hmL : (L:ℝ)*((↑(u+r):ℝ)+1) ≤ m := by exact_mod_cast hm
    have he : W*(z+((↑(u+r):ℝ)+1)*mass d (eul Q)) ≤ m := by
      calc
        _ ≤ W*((z+mass d (eul Q))*((↑(u+r):ℝ)+1)) := mul_le_mul_of_nonneg_left (by
          nlinarith [mul_nonneg hz (Nat.cast_nonneg (α:=ℝ) (u+r))]) hw
        _ ≤ _ := by rw [←mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_right (hL i) (by positivity)) hmL
    apply le_of_mul_le_mul_left _ hm0
    rw [pow_succ,←Nat.add_assoc]
    convert le_trans (mul_le_mul_of_nonneg_left e hw)
      (show W*(_*(B*c^m)) ≤ m*(B*c^m) by
        rw [←mul_assoc];exact mul_le_mul_of_nonneg_right he (by positivity)) using 1
    ring

theorem coeff_Shift (Q : PS) (m r : ℕ) (f : PS) :
    coeff m (Q.divXPowOrder^r*f) = coeff (m+Q.order.toNat*r) (Q^r*f) := by
  rw [←coeff_X_pow_mul _ (Q.order.toNat*r) m,←mul_assoc,pow_mul,
    ←mul_pow,X_pow_order_mul_divXPowOrder]

def radGood (f : PS) := ∃ p : PS, p≠0 ∧ poly p ∧ poly (p*f)

theorem differential_rat (hs : differential v Q P)
    (hg : ∀ c : ℝ, 1 < c → ∃ u : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ i m, ‖coeff m (Q^u*v i)‖ ≤ B*c^m)
    (hi : ∀ i u, fracInt (Q^u*v i)) (i : ι) : radGood (v i) := by
  let a := coeff 0 (divXPowOrder Q)
  have ha : a ≠ 0 := by
    unfold a
    rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_divXPowOrder]
    exact coeff_order hs.1
  let W := ‖(16:ℚ)/a‖
  have hw : 0 ≤ W := norm_nonneg _
  obtain ⟨d₁,h₁⟩ := eul_poly hs.2.1
  obtain ⟨d₂,h₂⟩ := hs.2.1
  choose dk hk using (show ∀ x : ι × ι, ∃ n, cutAt n (P x.1 x.2) from fun x => hs.2.2.1 _ _)
  obtain ⟨d₃,h₃⟩ := (Set.finite_range dk).bddAbove
  let d := d₁+d₂+d₃
  have hd : cutAt d (eul Q) := fun m hm => h₁ _ (by unfold d at *;omega)
  have hp : ∀ i j, cutAt d (P i j) := by
    intro l j m hm
    have he : dk (l,j) ≤ d₃ := h₃ ⟨(l,j),rfl⟩
    exact hk (l,j) _ (by unfold d at *;omega)
  obtain ⟨T,hT⟩ := (Set.finite_range fun i => W*((∑ j, mass d (P i j))+mass d (eul Q))).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt T
  let L := d+Q.order.toNat+N+1
  have hL : 0 < L := by unfold L;omega
  have hL' : d ≤ L := by unfold L;omega
  have hg' (l : ι) : W*((∑ j, mass d (P l j))+mass d (eul Q)) ≤ L := by
    exact (le_trans (hT (show W*((∑ j, mass d (P l j))+mass d (eul Q)) ∈ _ from
      ⟨l,rfl⟩)) hN.le).trans (by exact_mod_cast (show N ≤ L by unfold L;omega))
  let K := 2*L
  have hK : 0 < K := by unfold K;omega
  obtain ⟨c,hc0,hc1,hc2⟩ := exists_pow_btwn (show 12*K ≠ 0 by omega)
    (show (1:ℝ)<2 by norm_num) (by norm_num)
  have hc : 1 < c := by
    by_contra! ht
    exact not_le.mpr hc1 (pow_le_one₀ hc0.le ht)
  obtain ⟨u,B,hB,hv⟩ := hg c hc
  have he : ∀ r ≥ u, ∃ p : PS, cutAt (K*r+1) p ∧
      ((4:ℝ)^r)^2 ≤ ‖coeff 0 p‖ ∧ ∀ m ≥ K*r, ‖coeff m (p*(Q^u*v i))‖ ≤ B*c^(m+K*r) := by
    intro r hr
    let p := PowerSeries.C ((16:ℚ)/a)^r * Q.divXPowOrder^r
    refine ⟨p,?_,?_,?_⟩
    · have hp' : cutAt (K+1) Q.divXPowOrder := by
        intro j hj
        rw [coeff_divXPowOrder,h₂ _ (by unfold K L d at *;omega)]
      intro j hj
      unfold p
      rw [←map_pow,coeff_C_mul,pcut_pow hp' _ _ hj,mul_zero]
    · rw [coeff_zero_eq_constantCoeff_apply]
      have e : constantCoeff p=(16:ℚ)^r := by
        unfold p
        rw [map_mul,map_pow,map_pow,constantCoeff_C,←mul_pow,←coeff_zero_eq_constantCoeff_apply,
          show coeff 0 Q.divXPowOrder=a from rfl,div_mul_cancel₀ _ ha]
      rw [e,norm_pow,pow_right_comm]
      norm_num [←Rat.norm_cast_real]
    · intro m hm
      have hm' : L*(u+r) ≤ m+Q.order.toNat*r := by unfold K at hm;nlinarith
      have ht := high_coeff hs hd hp hL' hL hB hc.le hw hg' hv r _ hm' i
      have he : Q^(u+r)*v i=Q^r*(Q^u*v i) := by rw [add_comm,pow_add,mul_assoc]
      rw [he,←coeff_Shift] at ht
      unfold p
      rw [←map_pow,mul_assoc,coeff_C_mul,norm_mul,norm_pow]
      exact le_trans ht (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.le
        (Nat.add_le_add_left (Nat.mul_le_mul_right r (by unfold K L;omega)) _)) hB)
  obtain ⟨p,hp,hpp,hpt⟩ := determinant_test hK hc hc2.le _ (hi i u) B hB (hv i) u he
  exact ⟨p*Q^u,mul_ne_zero hp (pow_ne_zero _ hs.1),hpp.mul (hs.2.1.pow u),
    by rw [mul_assoc];exact hpt⟩
end Differential

section Convergence
open Filter Topology FormalMultilinearSeries
variable {s t : ℝ} {f g : CS}

def term (f : CS) (z : ℂ) (n : ℕ) := z^n * coeff n f
def value (f : CS) (z : ℂ) := ∑' n, term f z n
def regular (s : ℝ) (f : CS) := ∀ z : ℂ, ‖z‖ < s → Summable (term f z)
theorem regular.mono (h : regular s f) (le : t ≤ s) : regular t f :=
  fun z hz => h z (hz.trans_le le)
theorem reg_poly (s : ℝ) (h : poly f) : regular s f := by
  obtain ⟨d,h⟩ := h
  intro z _
  apply summable_of_ne_finset_zero (s:=range d)
  intro i hi
  rw [term,h i (not_lt.mp (by simpa using hi)),mul_zero]
theorem regular.sub (a : regular s f) (b : regular s g) : regular s (f-g) := by
  intro z hz
  change Summable (fun n => term (f-g) z n)
  simpa only [term,map_sub,mul_sub] using (a z hz).sub (b z hz)
theorem regular.add (a : regular s f) (b : regular s g) : regular s (f+g) := by
  intro z hz
  change Summable (fun n => term (f+g) z n)
  simpa only [term,map_add,mul_add] using (a z hz).add (b z hz)
theorem term_mul (f g : CS) (z : ℂ) (n : ℕ) : term (f*g) z n =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, term f z p.1 * term g z p.2 := by
  rw [term,coeff_mul,mul_sum]
  apply sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [term,term,←he,pow_add]
  ring
theorem regular.mul (a : regular s f) (b : regular s g) : regular s (f*g) := by
  intro z hz
  change Summable (fun n => term (f*g) z n)
  simp_rw [term_mul]
  exact summable_sum_mul_antidiagonal_of_summable_norm' (a z hz).norm (a z hz)
    (b z hz).norm (b z hz)
theorem regular.val_mul (a : regular s f) (b : regular s g) {z : ℂ} (hz : ‖z‖ < s) :
    value (f*g) z = value f z * value g z := by
  simp only [value,term_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (a z hz).norm (b z hz).norm).symm
theorem regular.pow (a : regular s f) (n : ℕ) : regular s (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact reg_poly _ poly_one
  | succ n ih => rw [pow_succ];exact ih.mul a
theorem reg_fsum {w : ι → CS} (l : Finset ι) (h : ∀ i ∈ l, regular s (w i)) :
    regular s (∑ i ∈ l, w i) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty];exact reg_poly _ (by simpa using (poly_one (A:=ℂ)).sub poly_one)
  | insert i l hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem val_zero (f : CS) : value f 0=coeff 0 f := by
  rw [value,tsum_eq_single 0]
  · simp [term]
  intro b hb
  simp [term,zero_pow hb]

def ml (f : CS) := FormalMultilinearSeries.ofScalars ℂ (seqOf f)
theorem ml_val (f : CS) : (ml f).sum=value f := by
  funext z
  simp only [FormalMultilinearSeries.sum,ml,apply_eq_pow_smul_coeff,coeff_ofScalars,
    smul_eq_mul,seqOf,value,term]
theorem regular.analytic (h : regular s f) {z : ℂ} (hz : ‖z‖ < s) : AnalyticAt ℂ (value f) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
  let u : NNReal := ⟨r,hr0.le⟩
  have ht := (h (r:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0])).norm.tendsto_atTop_zero
  have he : ↑u ≤ (ml f).radius := by
    apply le_radius_of_tendsto _ (l:=0)
    simpa only [ml,norm_apply_eq_norm_coef,coeff_ofScalars,seqOf,u,term,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,mul_comm] using! ht
  rw [←ml_val]
  apply FormalMultilinearSeries.analyticOnNhd
  rw [Metric.mem_eball]
  exact lt_of_lt_of_le (by rw [edist_lt_coe,nndist_zero_right];exact hr) he

theorem val_poly (p : Polynomial ℂ) (z : ℂ) : value (p:CS) z = p.eval z := by
  rw [value,tsum_eq_sum (s:=range (p.natDegree+1)),Polynomial.eval_eq_sum_range]
  · simp only [term,Polynomial.coeff_coe,mul_comm]
  · intro i hi
    have h : p.natDegree < i := by simp [mem_range] at hi;omega
    rw [term,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt h,mul_zero]

theorem germ_series (h : regular s f) (hs : 0 < s) :
    HasFPowerSeriesAt (value f) (ml f) 0 := by
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hs] with z hz
  simp only [sub_zero,ml,coeff_ofScalars,seqOf,smul_eq_mul]
  exact (h z (by simpa [Metric.mem_ball] using hz)).hasSum

theorem germ_unique (h : regular s f) (h' : regular s g) (hs : 0 < s)
    (e : ∀ᶠ z in 𝓝 (0:ℂ), value f z=value g z) : f=g := by
  have hi := (germ_series h hs).eq_formalMultilinearSeries_of_eventually
    (germ_series h' hs) e
  ext m
  simpa [ml,seqOf] using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff m) hi

theorem mer_clear {F : ℂ → ℂ} {K : Set ℂ} (h : MeromorphicOn F K)
    (hk : IsCompact K) : ∃ p : Polynomial ℂ, p ≠ 0 ∧
      AnalyticOnNhd ℂ (fun z => p.eval z * F z) K := by
  have he (x : ℂ) : ∃ n : ℕ, x ∈ K → AnalyticAt ℂ (fun z => (z-x)^n * F z) x := by
    by_cases hx : x ∈ K
    · obtain ⟨n,hn⟩ := h x hx
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h' => False.elim (hx h')⟩
  choose n hn using he
  let U := fun x => {z | AnalyticAt ℂ (fun y => (y-x)^(n x) * F y) z}
  obtain ⟨l,_,hl⟩ := hk.elim_nhds_subcover U (fun x hx => (hn x hx).eventually_analyticAt)
  let factor (x : ℂ) := (Polynomial.X - Polynomial.C x)^(n x)
  refine ⟨∏ x ∈ l, factor x,prod_ne_zero_iff.mpr (fun x _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x)),?_⟩
  intro z hz
  obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hl hz)
  let p := ∏ y ∈ l.erase x, factor y
  have hp : AnalyticAt ℂ (fun y => p.eval y) z := by
    have h : regular (‖z‖+1) (p:CS) := reg_poly _ (poly_of_coe _)
    simpa only [funext (val_poly p)] using h.analytic (show ‖z‖ < ‖z‖+1 by linarith)
  have hx'' : AnalyticAt ℂ (fun y => (y-x)^(n x) * F y) z := hx'
  convert! hp.mul hx'' using 1
  funext y
  rw [←prod_erase_mul _ _ hx,Polynomial.eval_mul]
  simp only [p,factor,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Pi.mul_apply,mul_assoc]

theorem analytic_series {G : ℂ → ℂ} (ht : 0 < t)
    (h : AnalyticOnNhd ℂ G (Metric.closedBall 0 t)) :
    ∃ b : CS, regular t b ∧ ∀ z : ℂ, ‖z‖ < t → value b z=G z := by
  let r : NNReal := ⟨t,ht.le⟩
  have he := DifferentiableOn.hasFPowerSeriesOnBall (R:=r)
    h.differentiableOn (show 0 < r from ht)
  let p := cauchyPowerSeries G 0 r
  have hv (z : ℂ) (hz : ‖z‖ < t) :
      HasSum (term (PowerSeries.mk p.coeff) z) (G z) := by
    have hh := he.hasSum (y:=z) (by rw [Metric.mem_eball,edist_lt_coe,nndist_zero_right];exact hz)
    change HasSum (fun n => term _ _ n) _
    simpa only [p,term,coeff_mk,apply_eq_pow_smul_coeff,smul_eq_mul,zero_add] using! hh
  exact ⟨_,fun z hz => (hv z hz).summable,fun z hz => (hv z hz).tsum_eq⟩

theorem regular.factor (h : regular s f) (hf : coeff 0 f ≠ 0) (ht : 0 < t) (hts : t < s) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∃ b : CS, regular t b ∧ (p:CS)=f*b := by
  have hm : MeromorphicOn (value f)⁻¹ (Metric.closedBall (0:ℂ) t) := by
    intro z hz
    simp only [Metric.mem_closedBall,dist_zero_right] at hz
    exact (h.analytic (hz.trans_lt hts)).meromorphicAt.inv
  obtain ⟨p,hp,ha⟩ := mer_clear hm (isCompact_closedBall _ _)
  obtain ⟨b,hb,hb'⟩ := analytic_series ht ha
  refine ⟨p,hp,b,hb,germ_unique (reg_poly _ (poly_of_coe _)) ((h.mono hts.le).mul hb) ht ?_⟩
  have hc := (h.analytic (z:=0) (by rw [norm_zero];linarith)).continuousAt
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) ht,hc.eventually_ne (show value f 0≠0 by
    rwa [val_zero])] with z hz he
  simp only [Metric.mem_ball,dist_zero_right] at hz
  rw [val_poly,(h.mono hts.le).val_mul hb hz,hb' _ hz,Pi.inv_apply]
  field_simp

theorem regular.unshift (n : ℕ) (h : regular s (X^n*f)) : regular s f := by
  intro z hz
  by_cases he : z=0
  · subst z
    apply summable_of_ne_finset_zero (s:={0})
    intro b hb
    rw [term,zero_pow (by simpa using hb),zero_mul]
  have hs := ((summable_nat_add_iff n).mpr (h z hz)).mul_left (z^n)⁻¹
  apply hs.congr
  intro i
  simp only [term,coeff_X_pow_mul,pow_add]
  field_simp

theorem regular.norm_bound (h : regular s f) {r : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, r^n*‖coeff n f‖ ≤ M := by
  have hh := (h (r:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr])).norm
  refine ⟨∑' n, ‖term f (r:ℂ) n‖,tsum_nonneg (fun _ => norm_nonneg _),fun n => ?_⟩
  simpa only [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using
    hh.le_tsum n (fun _ _ => norm_nonneg _)

theorem regular.euler (h : regular s f) : regular s (eul f) := by
  intro z hz
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
  obtain ⟨M,_,hm⟩ := h.norm_bound hr0 hr'
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=‖z‖/r)
    (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_lt_one hr0];exact hr)
  apply Summable.of_norm_bounded (hs.mul_right M)
  intro i
  rw [term,norm_mul,norm_pow,eul_coeff,norm_mul,Complex.norm_natCast,pow_one]
  calc
    _ = (i:ℝ)*(‖z‖/r)^i*(r^i*‖coeff i f‖) := by rw [div_pow];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm i) (by positivity)
theorem regular.deriv (h : regular s f) : regular s (derivative ℂ f) :=
  regular.unshift 1 (by rw [pow_one];exact h.euler)

theorem regular.polynomialize (h : regular s f) (hf : f≠0) (ht : 0 < t) (hts : t<s)
    (he : regular s (f*g)) : ∃ p : Polynomial ℂ, p≠0 ∧ regular t ((p:CS)*g) := by
  let b := divXPowOrder f
  have hb : regular s b := regular.unshift f.order.toNat (by
    unfold b;rw [X_pow_order_mul_divXPowOrder];exact h)
  have hg : regular s (b*g) := regular.unshift f.order.toNat (by
    unfold b;rw [←mul_assoc,X_pow_order_mul_divXPowOrder];exact he)
  obtain ⟨p,hp,x,hx,e⟩ := hb.factor (by
    unfold b;rw [coeff_zero_eq_constantCoeff_apply,Ne,constantCoeff_divXPowOrder_eq_zero_iff]
    exact hf) ht hts
  exact ⟨p,hp,by rw [e,mul_comm b,mul_assoc];exact hx.mul (hg.mono hts.le)⟩

def localQ (s : ℝ) (f : CS) := ∃ b : CS, b≠0 ∧ regular s b ∧ regular s (b*f)
def localF (f : CS) := ∀ s : ℝ, 0 < s → s < 1 → localQ s f
def castC : PS →+* CS := PowerSeries.map (Rat.castHom ℂ)
theorem castC_poly {a : PS} (h : poly a) : poly (castC a) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun i hi => by rw [castC,coeff_map,h _ hi,map_zero]⟩
theorem castC_eul (a : PS) : castC (eul a)=eul (castC a) := by
  ext i
  rw [eul_coeff,castC,coeff_map,coeff_map,eul_coeff,map_mul,map_natCast]
theorem castC_norm (a : PS) (n : ℕ) : ‖coeff n (castC a)‖=‖coeff n a‖ := by
  rw [castC,coeff_map,Rat.coe_castHom,Complex.norm_ratCast,←Rat.norm_cast_real,Real.norm_eq_abs]

variable [Fintype ι] {v : ι → PS} {Q : PS} {P : ι → ι → PS}

theorem common_poly (hm : ∀ i, localF (castC (v i))) (ht : 0 < t) (ht' : t < 1) :
    ∃ p : Polynomial ℂ, p≠0 ∧ ∀ i, regular t ((p:CS)*castC (v i)) := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht'
  have he (i : ι) : ∃ p : Polynomial ℂ, p≠0 ∧ regular t ((p:CS)*castC (v i)) := by
    obtain ⟨b,hb,hk,hv⟩ := hm i s (ht.trans hs) hs'
    exact hk.polynomialize hb ht hs hv
  choose p hp h using he
  refine ⟨∏ i, p i,prod_ne_zero_iff.mpr (fun i _ => hp i),fun i => ?_⟩
  rw [←prod_erase_mul _ _ (mem_univ i),Polynomial.coe_mul,mul_assoc]
  exact (reg_poly _ (poly_of_coe _)).mul (h i)

theorem lower_poly (h : differential v Q P) (p : Polynomial ℂ)
    (u : ℕ) (he : ∀ i, regular t ((p:CS)*castC Q^u*castC (v i))) (i : ι) :
    regular t ((Polynomial.derivative p:CS)*castC Q^(u+1)*castC (v i)) := by
  let M := castC Q
  have hm := reg_poly t (castC_poly h.2.1)
  have hj := congrArg castC (h.2.2.2 i)
  simp only [map_mul,map_sum,castC_eul] at hj
  have hf : regular t (∑ j, castC (P i j)*((p:CS)*M^u*castC (v j))) :=
    reg_fsum _ (fun j _ => (reg_poly _ (castC_poly (h.2.2.1 i j))).mul (he j))
  have hg : regular t (PowerSeries.C (u:ℂ) * eul M * ((p:CS)*M^u*castC (v i))) :=
    ((reg_poly _ (poly_const _)).mul hm.euler).mul (he i)
  apply regular.unshift 1
  have hsum : ∑ j, castC (P i j)*((p:CS)*M^u*castC (v j)) =
      (p:CS)*M^u*(M*eul (castC (v i))) := by
    unfold M
    rw [hj,mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [hsum] at hf
  have hd := ((hm.mul (he i).euler).sub hf).sub hg
  convert hd using 1
  rw [eul_mul,eul_mul,←derivative_coe]
  unfold M eul
  rw [derivative_pow,map_natCast]
  cases u with
  | zero => simp;ring
  | succ u => rw [Nat.add_sub_cancel];ring

theorem remove_poly (h : differential v Q P) (p : Polynomial ℂ) (hp : p ≠ 0)
    (u : ℕ) (he : ∀ i, regular t ((p:CS)*castC Q^u*castC (v i))) :
    ∃ k : ℕ, ∀ i, regular t (castC Q^k*castC (v i)) := by
  by_cases hd : Polynomial.derivative p=0
  · have hp' := Polynomial.eq_C_of_derivative_eq_zero hd
    have hn : p.coeff 0 ≠ 0 := by intro e;rw [e,map_zero] at hp';contradiction
    refine ⟨u,fun i => ?_⟩
    have hi := (reg_poly t (poly_const (p.coeff 0)⁻¹)).mul (he i)
    rw [←mul_assoc,←mul_assoc,congrArg (fun q : Polynomial ℂ => (q:CS)) hp',
      Polynomial.coe_C,←map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at hi
    exact hi
  exact remove_poly h _ hd (u+1) (lower_poly h p u he)
termination_by p.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt (fun e => hd (Polynomial.derivative_eq_zero.mpr e))

theorem mer_rat (h : differential v Q P)
    (hm : ∀ i, localF (castC (v i))) (hi : ∀ i u, fracInt (Q^u*v i)) (i : ι) :
    radGood (v i) := by
  apply differential_rat h _ hi
  intro c hc
  have hc0 : 0 < c := by linarith
  obtain ⟨s,hs,hs'⟩ := exists_between (inv_lt_one_of_one_lt₀ hc)
  have hs0 := (inv_pos.mpr hc0).trans hs
  obtain ⟨p,hp,hv⟩ := common_poly hm hs0 hs'
  obtain ⟨u,hu⟩ := remove_poly h p hp 0 (t:=s) (by simpa using hv)
  choose B hb hb' using fun j => (hu j).norm_bound (inv_pos.mpr hc0) hs
  obtain ⟨M,hM⟩ := (Set.finite_range B).bddAbove
  refine ⟨u,max M 0,le_max_right _ _,fun j n => ?_⟩
  have hn := hb' j n
  rw [←map_pow,←map_mul,castC_norm,inv_pow,inv_mul_le_iff₀ (by positivity)] at hn
  rw [mul_comm (max M 0)]
  exact le_trans hn (mul_le_mul_of_nonneg_left ((hM ⟨j,rfl⟩).trans (le_max_left _ _))
    (by positivity))
end Convergence

theorem Q_inj : Function.Injective toQ :=
  PowerSeries.map_injective (Int.castRingHom ℚ) (fun _ _ h => Int.cast_injective (α:=ℚ) h)
theorem C_inj : Function.Injective castC :=
  PowerSeries.map_injective (Rat.castHom ℂ) (fun _ _ h => Rat.cast_injective h)
theorem Q_ne {b : S} (hb : b ≠ 0) : toQ b≠0 :=
  fun e => hb (Q_inj (e.trans (map_zero _).symm))
theorem Q_eul (a : S) : toQ (eul a)=eul (toQ a) := by
  ext i
  rw [eul_coeff,toQ,coeff_map,coeff_map,eul_coeff,map_mul,map_natCast]
theorem Q_X : toQ X=X := PowerSeries.map_X _
theorem Q_poly {a : S} (ha : poly a) : poly (toQ a) := by
  obtain ⟨d,h⟩ := ha
  exact ⟨d,fun j hj => by rw [toQ,coeff_map,h _ hj,map_zero]⟩
theorem poly_of_Q {a : S} (ha : poly (toQ a)) : poly a := by
  obtain ⟨d,h⟩ := ha
  refine ⟨d,fun j hj => ?_⟩
  have e := h _ hj
  rw [toQ,coeff_map,Int.coe_castRingHom,Int.cast_eq_zero] at e
  exact e

theorem fracOfPair {a b : S} {f : PS} (hb : b≠0) (he : toQ b*f=toQ a) :
    fracInt f := by
  let n := b.order.toNat
  have hp : X^n ∣ a := by
    have hh : X^n ∣ toQ a := by
      rw [←he,←X_pow_order_mul_divXPowOrder (f:=b),map_mul,map_pow,Q_X]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [X_pow_dvd_iff] at hh ⊢
    intro i hi
    have h := hh i hi
    rw [toQ,coeff_map,Int.coe_castRingHom,Int.cast_eq_zero] at h
    exact h
  obtain ⟨u,rfl⟩ := hp
  refine ⟨u,b.divXPowOrder,?_,?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply,Ne,constantCoeff_divXPowOrder_eq_zero_iff];exact hb
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R:=ℚ)))
  rw [←Q_X,←map_pow,←mul_assoc,←map_mul,←map_mul,X_pow_order_mul_divXPowOrder]
  exact he

def slow (s : ℝ) (a : S) := regular s (castC (toQ a))
def nice (s : ℝ) (f : PS) :=
  ∃ a b : S, b≠0 ∧ slow s b ∧ slow s a ∧ toQ b*f=toQ a
def good (f : PS) := ∀ s : ℝ, 0 < s → s < 1 → nice s f

variable {s : ℝ} {a b : S} {f g : PS}
theorem slow.mul (ha : slow s a) (hb : slow s b) : slow s (a*b) := by
  unfold slow
  rw [map_mul,map_mul]
  exact regular.mul ha hb
theorem slow.sub (ha : slow s a) (hb : slow s b) : slow s (a-b) := by
  unfold slow
  rw [map_sub,map_sub]
  exact regular.sub ha hb
theorem slow.add (ha : slow s a) (hb : slow s b) : slow s (a+b) := by
  unfold slow
  rw [map_add,map_add]
  exact regular.add ha hb
theorem slow.euler (ha : slow s a) : slow s (eul a) := by
  unfold slow
  rw [Q_eul,castC_eul]
  exact regular.euler ha
theorem poly_slow (ha : poly a) : slow s a := reg_poly s (castC_poly (Q_poly ha))

theorem goodQ (h : ∀ t : ℝ, 0 < t → t < 1 → slow t a) : good (toQ a) := by
  intro t ht ht'
  exact ⟨a,1,one_ne_zero,poly_slow poly_one,h t ht ht',by rw [map_one,one_mul]⟩

theorem good.frac (h : good f) : fracInt f := by
  obtain ⟨a,b,hb,_,_,e⟩ := h (1/2) (by norm_num) (by norm_num)
  exact fracOfPair hb e
theorem good.local (h : good f) : localF (castC f) := by
  intro t ht ht'
  obtain ⟨a,b,hb,hb',ha,e⟩ := h t ht ht'
  refine ⟨castC (toQ b),fun he => Q_ne hb (C_inj (he.trans (map_zero _).symm)),hb',?_⟩
  rw [←map_mul,e];exact ha

theorem nice.add (h : nice s f) (k : nice s g) : nice s (f+g) := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  obtain ⟨x,y,hy,hy',hx,e'⟩ := k
  refine ⟨a*y+b*x,b*y,mul_ne_zero hb hy,hb'.mul hy',(ha.mul hy').add (hb'.mul hx),?_⟩
  simp only [map_mul,map_add];linear_combination toQ y*e+toQ b*e'

theorem nice.sub (h : nice s f) (k : nice s g) : nice s (f-g) := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  obtain ⟨x,y,hy,hy',hx,e'⟩ := k
  refine ⟨a*y-b*x,b*y,mul_ne_zero hb hy,hb'.mul hy',(ha.mul hy').sub (hb'.mul hx),?_⟩
  simp only [map_mul,map_sub];linear_combination toQ y*e-toQ b*e'
theorem nice.mul (h : nice s f) (k : nice s g) : nice s (f*g) := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  obtain ⟨x,y,hy,hy',hx,e'⟩ := k
  refine ⟨a*x,b*y,mul_ne_zero hb hy,hb'.mul hy',ha.mul hx,?_⟩
  rw [map_mul,map_mul,←e,←e'];ring
theorem nice.cancel (h : nice s f) (k : nice s (f*g)) (hf : f≠0) : nice s g := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  obtain ⟨x,y,hy,hy',hx,e'⟩ := k
  have hn : a ≠ 0 := fun h => mul_ne_zero (Q_ne hb) hf (by rw [e,h,map_zero])
  refine ⟨b*x,a*y,mul_ne_zero hn hy,ha.mul hy',hb'.mul hx,?_⟩
  rw [map_mul,map_mul,←e,←e'];ring
theorem nice.euler (h : nice s f) : nice s (eul f) := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  refine ⟨b*eul a-a*eul b,b*b,mul_ne_zero hb hb,hb'.mul hb',
    (hb'.mul ha.euler).sub (ha.mul hb'.euler),?_⟩
  simp only [map_sub,map_mul,Q_eul,←e,eul_mul];ring
theorem good.add (h : good f) (k : good g) : good (f+g) :=
  fun t ht ht' => (h _ ht ht').add (k _ ht ht')
theorem good.sub (h : good f) (k : good g) : good (f-g) :=
  fun t ht ht' => (h _ ht ht').sub (k _ ht ht')
theorem good.mul (h : good f) (k : good g) : good (f*g) :=
  fun t ht ht' => (h _ ht ht').mul (k _ ht ht')
theorem good.cancel (h : good f) (k : good (f*g)) (hf : f≠0) : good g :=
  fun t ht ht' => (h _ ht ht').cancel (k _ ht ht') hf
theorem good.euler (h : good f) : good (eul f) :=
  fun t ht ht' => (h _ ht ht').euler
theorem good_one : good 1 := by rw [←map_one toQ];exact goodQ (fun _ _ _ => poly_slow poly_one)
theorem good_zero : good 0 := by simpa using good_one.sub good_one
theorem good.pow (h : good f) (n : ℕ) : good (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact good_one
  | succ n ih => rw [pow_succ];exact ih.mul h
theorem goodSum {w : ι → PS} (l : Finset ι) (h : ∀ i ∈ l, good (w i)) :
    good (∑ i ∈ l, w i) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty];exact good_zero
  | insert i l hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem clearQ (h : poly f) : ∃ b a : S, b ≠ 0 ∧ poly b ∧ poly a ∧ toQ b*f=toQ a := by
  obtain ⟨p,rfl⟩ := h.coe
  clear h
  induction p using Polynomial.induction_on with
  | C r =>
    refine ⟨PowerSeries.C (r.den:ℤ),PowerSeries.C r.num,?_,poly_const _,poly_const _,?_⟩
    · exact fun he => r.den_ne_zero (by
        have hh := congrArg constantCoeff he;simpa using hh)
    rw [Polynomial.coe_C,toQ,PowerSeries.map_C,PowerSeries.map_C,
      Int.coe_castRingHom]
    dsimp only
    rw [Int.cast_natCast,
      ←map_mul,mul_comm (↑r.den:ℚ),Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨b,a,hb,hb',ha,e⟩ := hp
    obtain ⟨y,x,hy,hy',hx,e'⟩ := hq
    refine ⟨b*y,a*y+b*x,mul_ne_zero hb hy,hb'.mul hy',(ha.mul hy').add (hb'.mul hx),?_⟩
    simp only [map_add,map_mul,Polynomial.coe_add]
    linear_combination toQ y*e+toQ b*e'
  | monomial n r ih =>
    obtain ⟨b,a,hb,hb',ha,e⟩ := ih
    refine ⟨b,a*X,hb,hb',ha.mul poly_X,?_⟩
    rw [pow_succ,←mul_assoc,Polynomial.coe_mul,Polynomial.coe_X,←mul_assoc,e,map_mul,Q_X]
theorem good_poly (h : poly f) : good f := by
  obtain ⟨b,a,hb,hb',ha,e⟩ := clearQ h
  exact fun t ht ht' => ⟨a,b,hb,poly_slow hb',poly_slow ha,e⟩
theorem no_quad_Q {p q r : PS} (hp : poly p) (hq : poly q) (hr : poly r)
    (h : p+q*toQ Hser+r*toQ Hser^2=0) : p=0 ∧ q=0 ∧ r=0 := by
  obtain ⟨x,l,hx,hx',hl,e⟩ := clearQ hp
  obtain ⟨y,m,hy,hy',hm,e'⟩ := clearQ hq
  obtain ⟨z,n,hz,hz',hn,e''⟩ := clearQ hr
  have hh : l*y*z+(x*m*z)*Hser+(x*y*n)*Hser^2=0 := by
    apply Q_inj
    simp only [map_add,map_mul,map_pow,map_zero,←e,←e',←e'']
    linear_combination toQ x*toQ y*toQ z*h
  obtain ⟨hf,hg,hk⟩ := no_quadratic ((hl.mul hy').mul hz') ((hx'.mul hm).mul hz')
    ((hx'.mul hy').mul hn) hh
  have el := (mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hz)).resolve_right hy
  have em := (mul_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right hz)).resolve_left hx
  have en := (mul_eq_zero.mp hk).resolve_left (mul_ne_zero hx hy)
  rw [el,map_zero] at e;rw [em,map_zero] at e';rw [en,map_zero] at e''
  exact ⟨(mul_eq_zero.mp e).resolve_left (Q_ne hx),(mul_eq_zero.mp e').resolve_left (Q_ne hy),
    (mul_eq_zero.mp e'').resolve_left (Q_ne hz)⟩
theorem isRat [Fintype ι] {v : ι → PS} {Q : PS} {P : ι → ι → PS} (h : differential v Q P)
    (hv : ∀ i, good (v i)) (i : ι) : radGood (v i) :=
  mer_rat h (fun j => (hv j).local) (fun j n => (((good_poly h.2.1).pow n).mul (hv j)).frac) i

theorem nice.mono {t : ℝ} (h : nice s f) (ht : t ≤ s) : nice t f := by
  obtain ⟨u,v,hv,hv',hu,e⟩ := h
  exact ⟨u,v,hv,regular.mono hv' ht,regular.mono hu ht,e⟩
theorem nice.unique {x y z : PS} (h : ¬nice s z) (hx : nice s x) (hy : nice s y)
    (he : x+y*z=0) : x=0 ∧ y=0 := by
  by_cases h' : y=0
  · exact ⟨by simpa [h'] using he,h'⟩
  apply False.elim
  apply h
  apply hy.cancel _ h'
  rw [show y*z=x-x-x by linear_combination he]
  exact (hx.sub hx).sub hx

def along (d f : PS) :=
  ∃ c x y : PS, c ≠ 0 ∧ good c ∧ good x ∧ good y ∧ c*f=x+y*d
def locAlong (s : ℝ) (d f : PS) :=
  ∃ c x y : PS, c ≠ 0 ∧ nice s c ∧ nice s x ∧ nice s y ∧ c*f=x+y*d
def locSpan (s : ℝ) (d x : PS) := ∃ a b : PS, nice s a ∧ nice s b ∧ x=a+b*d

variable {d : PS}

theorem locAlong.form (hd : nice s (d^2)) {p : PS} (ne : p≠0)
    (h : locSpan s d p) (k : locSpan s d (p*f)) : locAlong s d f := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨x,y,hx,hy,he⟩ := k
  by_cases h' : u-v*d=0
  · have hv' : v≠0 := by intro e;apply ne;simp [sub_eq_zero.mp h',e]
    have hD := hv.cancel (g:=d) (by rw [←sub_eq_zero.mp h'];exact hu) hv'
    exact ⟨_,x+y*d,u-u,ne,hu.add (hv.mul hD),hx.add (hy.mul hD),hu.sub hu,by simpa using he⟩
  refine ⟨u*u-v*v*d^2,u*x-v*y*d^2,u*y-v*x,?_,(hu.mul hu).sub ((hv.mul hv).mul hd),
    (hu.mul hx).sub ((hv.mul hy).mul hd),(hu.mul hy).sub (hv.mul hx),?_⟩
  · rw [show u*u-v*v*d^2=(u-v*d)*(u+v*d) by ring]
    exact mul_ne_zero h' ne
  · linear_combination (u-v*d)*he

theorem to_along (h : ∀ t : ℝ, 0 < t → t < 1 → locAlong t d f) : along d f := by
  by_cases hd : good d
  · refine ⟨1,f,0,one_ne_zero,good_one,?_,good_zero,by ring⟩
    intro t ht ht'
    obtain ⟨c,x,y,hc,u,v,w,e⟩ := h t ht ht'
    exact u.cancel (by rw [e];exact v.add (w.mul (hd _ ht ht'))) hc
  unfold good at hd
  push Not at hd
  obtain ⟨t,ht,ht',hnt⟩ := hd
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h t ht ht'
  have un : IsUnit (divXPowOrder c) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,
      constantCoeff_divXPowOrder_eq_zero_iff]
    exact hc
  obtain ⟨a,ea⟩ := un.dvd (a:=x)
  obtain ⟨b,eb⟩ := un.dvd (a:=y)
  let p : PS := X^c.order.toNat
  have hp : good p := good_poly (poly_X.pow _)
  have he : p*f=a+b*d := by
    apply mul_left_cancel₀ un.ne_zero
    rw [←X_pow_order_mul_divXPowOrder (f:=c),ea,eb] at e
    unfold p
    linear_combination e
  have hh (s : ℝ) (hs : 0 < s) (hs' : s < 1) : nice s a ∧ nice s b := by
    have np := hp t ht ht'
    have ku : nice t (divXPowOrder c) :=
      np.cancel (by unfold p;rw [X_pow_order_mul_divXPowOrder];exact u)
        (pow_ne_zero _ X_ne_zero)
    have ka := ku.cancel (g:=a) (by rw [←ea];exact v) un.ne_zero
    have kb := ku.cancel (g:=b) (by rw [←eb];exact w) un.ne_zero
    rcases le_or_gt s t with hl|hl
    · exact ⟨ka.mono hl,kb.mono hl⟩
    obtain ⟨g,x',y',hg,u',v',w',e'⟩ := h s hs hs'
    obtain ⟨la,lb⟩ := nice.unique hnt
      (((u'.mono hl.le).mul ka).sub (np.mul (v'.mono hl.le)))
      (((u'.mono hl.le).mul kb).sub (np.mul (w'.mono hl.le)))
      (by linear_combination p*e'-g*he)
    exact ⟨u'.cancel (by rw [sub_eq_zero.mp la];exact (hp _ hs hs').mul v') hg,
      u'.cancel (by rw [sub_eq_zero.mp lb];exact (hp _ hs hs').mul w') hg⟩
  exact ⟨p,a,b,pow_ne_zero _ X_ne_zero,hp,(fun _ u w => (hh _ u w).1),
    (fun _ u w => (hh _ u w).2),he⟩

theorem along.of_good (hf : good f) : along d f :=
  ⟨1,f,0,one_ne_zero,good_one,hf,good_zero,by ring⟩
theorem along.scale (h : along d f) (k : good g) : along d (g*f) := by
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h
  exact ⟨c,g*x,g*y,hc,u,k.mul v,k.mul w,by linear_combination g*e⟩
theorem along.add (h : along d f) (k : along d g) : along d (f+g) := by
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h
  obtain ⟨c',x',y',hc',u',v',w',e'⟩ := k
  exact ⟨c*c',c'*x+c*x',c'*y+c*y',mul_ne_zero hc hc',u.mul u',
    (u'.mul v).add (u.mul v'),(u'.mul w).add (u.mul w'),by linear_combination c'*e+c*e'⟩
theorem along.cancel (h : along d (g*f)) (hg : g≠0) (k : good g) : along d f := by
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h
  exact ⟨c*g,x,y,mul_ne_zero hc hg,u.mul k,v,w,by rw [mul_assoc];exact e⟩
theorem goodTwo : good (2:PS) := by rw [show (2:PS)=1+1 by norm_num];exact good_one.add good_one
theorem eul_sq (p : PS) : eul (p^2) = 2*p*eul p := by rw [pow_two,eul_mul];ring
theorem twoD (p : PS) : (2*p^2)*eul p = eul (p^2)*p := by rw [eul_sq];ring
theorem along.euler (hd : d ≠ 0) (hD : good (d^2)) (h : along d f) : along d (eul f) := by
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h
  have e' := congrArg eul e
  have addEuler (a b : PS) : eul (a+b) = eul a + eul b := by simp [eul,mul_add]
  rw [eul_mul,addEuler,eul_mul] at e'
  let R := 2*d^2
  have hr : good R := goodTwo.mul hD
  have hn : (2:PS)≠0 := by intro h;have := congrArg constantCoeff h;norm_num [map_ofNat] at this
  refine ⟨R*(c*c),R*(c*eul x-x*eul c),
    R*(c*eul y-y*eul c)+c*y*eul (d^2),mul_ne_zero (mul_ne_zero hn
      (pow_ne_zero 2 hd)) (mul_ne_zero hc hc),hr.mul (u.mul u),
      hr.mul ((u.mul v.euler).sub (v.mul u.euler)),
      (hr.mul ((u.mul w.euler).sub (w.mul u.euler))).add ((u.mul w).mul hD.euler),?_⟩
  unfold R
  linear_combination 2*d^2*c*e' - 2*d^2*eul c*e +c*y*twoD d

theorem along.unwind (h : along d f) :
    ∃ n : ℕ, ∃ x y : PS, good x ∧ good y ∧ X^n*f=x+y*d := by
  obtain ⟨c,x,y,hc,hc',hx,hy,e⟩ := h
  have un : IsUnit (divXPowOrder c) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,
      constantCoeff_divXPowOrder_eq_zero_iff]
    exact hc
  obtain ⟨a,ea⟩ := un.dvd (a:=x)
  obtain ⟨b,eb⟩ := un.dvd (a:=y)
  have hu : good (divXPowOrder c) :=
    (good_poly (poly_X.pow c.order.toNat)).cancel
      (by rw [X_pow_order_mul_divXPowOrder];exact hc') (pow_ne_zero _ X_ne_zero)
  refine ⟨c.order.toNat,a,b,hu.cancel (by rw [←ea];exact hx) un.ne_zero,
    hu.cancel (by rw [←eb];exact hy) un.ne_zero,?_⟩
  apply mul_left_cancel₀ un.ne_zero
  rw [←X_pow_order_mul_divXPowOrder (f:=c),ea,eb] at e
  linear_combination e

theorem poly_zero {F : Type} [CommRing F] : poly (0:PowerSeries F) := by
  simpa using (poly_one (A:=F)).sub poly_one
theorem poly_two : poly (2:PS) := by
  rw [show (2:PS)=1+1 by norm_num];exact poly_one.add poly_one
theorem two_ne : (2:PS) ≠ 0 := by
  intro h;have := congrArg constantCoeff h;norm_num [map_ofNat] at this
theorem good.unique (hd : ¬good d) (hx : good f) (hy : good g)
    (he : f+g*d=0) : f=0 ∧ g=0 := by
  by_cases h' : g=0
  · exact ⟨by simpa [h'] using he,h'⟩
  apply False.elim
  apply hd
  apply hy.cancel _ h'
  rw [show g*d=f-f-f by linear_combination he]
  exact (hx.sub hx).sub hx

section Split
variable [Fintype ι] {v x y : ι → PS} {Q : PS} {P : ι → ι → PS}
theorem eul_add (a b : PS) : eul (a+b)=eul a+eul b := by simp [eul,mul_add]
theorem diagonalize (h : differential v Q P) (n : ℕ) :
    ∃ P', differential (fun i => X^n*v i) Q P' := by
  let B := PowerSeries.C (n:ℚ)
  refine ⟨fun i j => P i j+if i=j then Q*B else 0,h.1,h.2.1,?_,?_⟩
  · intro i j
    apply (h.2.2.1 i j).add
    split
    · exact h.2.1.mul (poly_const _)
    · exact poly_zero
  intro i
  have he : eul ((X:PS)^n) = B*X^n := by
    ext m
    rw [eul_coeff,coeff_X_pow]
    unfold B
    rw [coeff_C_mul,coeff_X_pow]
    split_ifs with h <;> simp [h]
  simp only [eul_mul,he,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,
      ↓reduceIte]
  rw [show ∑ j, P i j*(X^n*v j)=X^n*∑ j, P i j*v j by
    rw [mul_sum];exact sum_congr rfl (fun j _ => by ring),←h.2.2.2 i]
  ring

theorem along.all (h : ∀ i, along d (v i)) :
    ∃ n : ℕ, ∃ x y : ι → PS, (∀ i, good (x i)) ∧ (∀ i, good (y i)) ∧
      ∀ i, X^n*v i=x i+y i*d := by
  choose k a b ha hb he using fun i => (h i).unwind
  obtain ⟨n,hn⟩ := (Set.finite_range k).bddAbove
  refine ⟨n,fun i => X^(n-k i)*a i,fun i => X^(n-k i)*b i,
    fun i => (good_poly (poly_X.pow _)).mul (ha i),
    fun i => (good_poly (poly_X.pow _)).mul (hb i),fun i => ?_⟩
  calc
    _ = X^(n-k i)*(X^(k i)*v i) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (hn ⟨i,rfl⟩)]
    _ = _ := by rw [he];ring

theorem split_eq (h : differential v Q P) (hd : ¬good d) (hD : poly (d^2))
    (hx : ∀ i, good (x i)) (hy : ∀ i, good (y i)) (he : ∀ i, v i=x i+y i*d) (i : ι) :
    Q*eul (x i)=∑ j, P i j*x j ∧
    (2*d^2*Q)*eul (y i)=∑ j, (2*d^2*P i j-(if i=j then Q*eul (d^2) else 0))*y j := by
  have hn : d ≠ 0 := by intro e;apply hd;rw [e];exact good_zero
  let p := 2*d^2
  have hp := goodTwo.mul (good_poly hD)
  let X₀ := Q*eul (x i)-∑ j, P i j*x j
  let Y₀ := p*Q*eul (y i)-(∑ j, p*P i j*y j-Q*eul (d^2)*y i)
  have hc : p*X₀+Y₀*d=0 := by
    have e := h.2.2.2 i
    simp only [he,eul_add,eul_mul,mul_add,sum_add_distrib] at e
    rw [show ∑ j, P i j*(y j*d)=(∑ j, P i j*y j)*d by
      rw [sum_mul];simp only [mul_assoc]] at e
    unfold X₀ Y₀
    rw [show ∑ j, p*P i j*y j=p*∑ j, P i j*y j by rw [mul_sum];simp only [mul_assoc]]
    unfold p
    linear_combination 2*d^2*e-Q*y i*twoD d
  have hq := good_poly h.2.1
  have gx : good X₀ := (hq.mul (hx i).euler).sub (goodSum _ fun j _ =>
    (good_poly (h.2.2.1 i j)).mul (hx j))
  have gy : good Y₀ := ((hp.mul hq).mul (hy i).euler).sub
    ((goodSum _ fun j _ => (hp.mul (good_poly (h.2.2.1 i j))).mul (hy j)).sub
    ((hq.mul (good_poly hD).euler).mul (hy i)))
  obtain ⟨ex,ey⟩ := good.unique hd (hp.mul gx) gy hc
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp ex).resolve_left
    (mul_ne_zero two_ne (pow_ne_zero 2 hn))),?_⟩
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte]
  exact sub_eq_zero.mp ey

theorem den_root {p q r : PS} (hp : poly p) (hq : poly q) (hr : poly r)
    (hn : p ≠ 0) (hD : poly (d^2)) (he : p*toQ Hser=q+r*d) : False := by
  have h : q^2-r^2*d^2+(0-2*p*q)*toQ Hser+p^2*toQ Hser^2=0 := by
    linear_combination (p*toQ Hser-q+r*d)*he
  have e := no_quad_Q ((hq.pow 2).sub ((hr.pow 2).mul hD))
    (poly_zero.sub ((poly_two.mul hp).mul hq)) (hp.pow 2) h
  exact pow_ne_zero 2 hn e.2.2

theorem no_span (h : differential v Q P) (hd : ¬good d) (hD : poly (d^2))
    (hx : ∀ i, good (x i)) (hy : ∀ i, good (y i)) (he : ∀ i, v i=x i+y i*d)
    (i : ι) (n : ℕ) (hi : v i=X^n*toQ Hser) : False := by
  have h₁ : differential x Q P :=
    ⟨h.1,h.2.1,h.2.2.1,fun j => (split_eq h hd hD hx hy he j).1⟩
  have hn : d ≠ 0 := by intro e;apply hd;rw [e];exact good_zero
  let P' (a b : ι) := 2*d^2*P a b-(if a=b then Q*eul (d^2) else 0)
  have h₂ : differential y (2*d^2*Q) P' := by
    refine ⟨mul_ne_zero (mul_ne_zero two_ne (pow_ne_zero 2 hn)) h.1,
      (poly_two.mul hD).mul h.2.1,?_,fun j => (split_eq h hd hD hx hy he j).2⟩
    intro a b
    unfold P'
    apply ((poly_two.mul hD).mul (h.2.2.1 a b)).sub
    split
    · exact h.2.1.mul (eul_poly hD)
    · exact poly_zero
  obtain ⟨p,hp,pp,px⟩ := isRat h₁ hx i
  obtain ⟨q,hq,pq,qy⟩ := isRat h₂ hy i
  exact den_root ((pp.mul pq).mul (poly_X.pow n)) (pq.mul px) (pp.mul qy)
    (mul_ne_zero (mul_ne_zero hp hq) (pow_ne_zero _ X_ne_zero)) hD
    (by linear_combination p*q*(he i-hi))

theorem no_mer_alg (h : differential v Q P) (hD : poly (d^2))
    (hh : ∀ j, along d (v j)) (i : ι) (hi : v i=toQ Hser) : False := by
  by_cases hd : good d
  · have hv (j : ι) : good (v j) := by
      obtain ⟨c,a,b,hc,u,x,y,e⟩ := hh j
      exact u.cancel (by rw [e];exact x.add (y.mul hd)) hc
    obtain ⟨p,hp,pp,pv⟩ := isRat h hv i
    rw [hi] at pv
    exact den_root pp pv poly_zero hp hD (by ring)
  obtain ⟨n,x,y,hx,hy,e⟩ := along.all hh
  obtain ⟨P',h'⟩ := diagonalize h n
  exact no_span h' hd hD hx hy e i n (by rw [hi])

end Split

def zsq := toQ (Z^2)
def plus : PS := 1+X^2
def minus : PS := 1-X^2
theorem zsq_eq : zsq*plus^2=X^2 := by
  have h : Z^2*(1+T^2)^2=T^2 := by rw [←mul_pow,←Tg]
  have e := congrArg toQ h
  rwa [map_mul,map_pow toQ (1+T^2),map_add,map_one,map_pow toQ (T:S),show T=(X:S) by rfl,Q_X] at e
theorem plus_poly : poly plus := poly_one.add (poly_X.pow 2)
theorem minus_poly : poly minus := poly_one.sub (poly_X.pow 2)
theorem plus_ne : plus ≠ 0 := by intro h;simpa [plus] using congrArg constantCoeff h
theorem minus_ne : minus ≠ 0 := by intro h;simpa [minus] using congrArg constantCoeff h

theorem z_has : HasSubst zsq := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero
  change constantCoeff zsq = 0
  simpa [plus] using congrArg constantCoeff zsq_eq

def plug : PS →+* PS := (PowerSeries.substAlgHom z_has).toRingHom
theorem plug_eq (p : PS) : plug p=PowerSeries.subst zsq p :=
  congrFun (PowerSeries.coe_substAlgHom z_has) p
theorem plugX : plug X=zsq := PowerSeries.substAlgHom_X z_has
theorem plugC (a : ℚ) : plug (PowerSeries.C a)=PowerSeries.C a := by rw [plug_eq,PowerSeries.subst_C];rfl
theorem chain_rate : plus * eul zsq = 2*minus*zsq := by
  have he := congrArg eul zsq_eq
  have h : eul ((X:PS)^2) = 2*X^2 := by simp [eul,derivative_pow,derivative_X];ring
  have h' : eul plus=2*X^2 := by rw [plus,eul_add,h];simp [eul]
  rw [eul_mul,eul_sq,h,h'] at he
  apply mul_left_cancel₀ plus_ne
  have h0 := zsq_eq
  unfold plus minus at *
  linear_combination he-2*h0
theorem chain_plug (a : PS) : plus*eul (plug a) = 2*minus*plug (eul a) := by
  have hh : derivative ℚ (plug a)=plug (derivative ℚ a)*derivative ℚ zsq :=
    by rw [plug_eq,plug_eq,derivative_subst z_has]
  unfold eul
  rw [hh,map_mul,plugX]
  have e := chain_rate
  unfold eul at e
  linear_combination plug (derivative ℚ a)*e

def values (k : ℕ) : PS := PowerSeries.mk (fun n =>
  (n:ℚ)^k * (OMA.S_oeis_a053617.a n : ℚ))
def moments (k : ℕ) := plug (values k)
theorem values_next (k : ℕ) : eul (values k)=values (k+1) := by
  ext n
  rw [eul_coeff,values,values,coeff_mk,coeff_mk,pow_succ];ring
theorem moments_next (k : ℕ) : plus*eul (moments k) = 2*minus*moments (k+1) := by
  rw [moments,chain_plug,values_next];rfl
theorem moments_along (hd : d≠0) (hD : poly (d^2)) (h : along d (moments 0)) (k : ℕ) :
    along d (moments k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply along.cancel (g:=2*minus) _ (mul_ne_zero two_ne minus_ne)
      (goodTwo.mul (good_poly minus_poly))
    rw [←moments_next]
    exact (ih.euler hd (good_poly hD)).scale (good_poly plus_poly)

theorem moments_zero : moments 0=toQ Hser := by
  ext m
  let c := OMA.S_oeis_a053617.a
  have hd (j : ℕ) (hj : m < j) : coeff m ((Z^2)^j)=0 := by
    exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (zdiv.trans (dvd_pow_self _
      (by decide : (2:ℕ) ≠ 0))) j) _ hj
  have hcast (j : ℕ) : coeff m (zsq^j)=(↑(coeff m ((Z^2)^j):ℤ):ℚ) := by
    rw [zsq,←map_pow,toQ,coeff_map];rfl
  have h := (WithPiTopology.hasSum_iff_hasSum_coeff ℤ |>.mp (walk_sum zdiv)) m
  have he : coeff m Hser=∑ j ∈ range (m+1), (c j:ℤ)*coeff m ((Z^2)^j) := by
    rw [H_eq,←h.tsum_eq,tsum_eq_sum (s:=range (m+1))]
    · apply sum_congr rfl
      intro j _
      rw [←map_natCast (PowerSeries.C (R:=ℤ)),coeff_C_mul]
    · intro j hj
      simp only [mem_range] at hj
      rw [←map_natCast (PowerSeries.C (R:=ℤ)),coeff_C_mul,hd _ (by omega),mul_zero]
  let e := Finsupp.single () m
  have hu : e ()=m := Finsupp.single_eq_same
  rw [moments,plug_eq,toQ,coeff_map,he,map_sum,coeff_def hu,coeff_subst z_has,
    finsum_eq_sum_of_support_subset _ (s:=range (m+1))]
  · apply sum_congr rfl
    intro j _
    rw [←coeff_def hu,hcast,values,coeff_mk,pow_zero,one_mul,smul_eq_mul,
      map_mul,map_natCast]
    rfl
  · intro j hj
    by_contra hn
    change j ∉ range (m+1) at hn
    simp only [mem_range] at hn
    apply hj
    dsimp only
    rw [←coeff_def hu,hcast,hd _ (by omega)]
    simp

theorem plug_ne (h : f≠0) : plug f≠0 := by
  have hu : IsUnit f.divXPowOrder := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,
      constantCoeff_divXPowOrder_eq_zero_iff];exact h
  have hz : zsq≠0 := fun e => pow_ne_zero 2 X_ne_zero (zsq_eq.symm.trans
    (by rw [e,zero_mul]))
  rw [←X_pow_order_mul_divXPowOrder (f:=f),map_mul,map_pow,plugX]
  exact mul_ne_zero (pow_ne_zero _ hz) (hu.map plug).ne_zero

theorem poly_sum {v : ι → PS} (l : Finset ι) (hv : ∀ i ∈ l, poly (v i)) :
    poly (∑ i ∈ l, v i) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty];exact poly_zero
  | insert i l hi ih =>
    rw [sum_insert hi]
    exact (hv i (mem_insert_self _ _)).add (ih (fun j hj => hv j (mem_insert_of_mem hj)))

theorem plug_poly (h : poly f) : ∃ b : PS, b≠0 ∧ poly b ∧ poly (b*plug f) := by
  obtain ⟨p,rfl⟩ := h.coe
  clear h
  induction p using Polynomial.induction_on with
  | C a => exact ⟨1,one_ne_zero,poly_one,by rw [one_mul,Polynomial.coe_C,plugC];exact poly_const _⟩
  | add p q hp hq =>
    obtain ⟨b,hb,hb',he⟩ := hp
    obtain ⟨c,hc,hc',he'⟩ := hq
    refine ⟨b*c,mul_ne_zero hb hc,hb'.mul hc',?_⟩
    rw [Polynomial.coe_add,map_add,mul_add,mul_right_comm b c,mul_assoc b c]
    exact (he.mul hc').add (hb'.mul he')
  | monomial i a ih =>
    obtain ⟨b,hb,hb',he⟩ := ih
    refine ⟨b*plus^2,mul_ne_zero hb (pow_ne_zero 2 plus_ne),hb'.mul (plus_poly.pow 2),?_⟩
    rw [pow_succ Polynomial.X i,←mul_assoc,Polynomial.coe_mul,Polynomial.coe_X,map_mul,plugX,
      mul_mul_mul_comm,mul_comm (plus^2),zsq_eq]
    exact he.mul (poly_X.pow 2)
theorem clear_all [Fintype ι] (w : ι → PS) (h : ∀ j, poly (w j)) :
    ∃ b : PS, b≠0 ∧ poly b ∧ ∀ j, poly (b*plug (w j)) := by
  choose p hp hn h' using fun j => plug_poly (h j)
  have e (l : Finset ι) : poly (∏ j ∈ l, p j) := by
    induction l using Finset.induction_on with
    | empty => rw [prod_empty];exact poly_one
    | insert i l hi ih => rw [prod_insert hi];exact (hn _).mul ih
  refine ⟨∏ j, p j,prod_ne_zero_iff.mpr (fun j _ => hp j),e _,fun j => ?_⟩
  rw [←prod_erase_mul _ _ (mem_univ j),mul_assoc]
  exact (e _).mul (h' j)

def seqP := fun n : ℕ => (OMA.S_oeis_a053617.a n:ℚ)
def linPol (r : ℕ) (p : ℕ → Polynomial ℚ) (k : ℕ) : PS :=
  ∑ i ∈ range (r+1), X^(r-i)*PowerSeries.C ((p i).coeff k)

theorem linPol_poly (r : ℕ) (p : ℕ → Polynomial ℚ) (k : ℕ) : poly (linPol r p k) :=
  poly_sum _ fun i _ => (poly_X.pow _).mul (poly_const _)
theorem linPol_ne {r k i : ℕ} {p : ℕ → Polynomial ℚ} (hi : i ≤ r)
    (hd : (p i).coeff k ≠ 0) : linPol r p k ≠ 0 := by
  intro h
  have he := congrArg (coeff (r-i)) h
  rw [linPol,map_sum,map_zero,sum_eq_single_of_mem i (mem_range.mpr (by omega)),
    coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_C] at he
  · exact hd he
  intro j hj hji
  simp only [mem_range] at hj
  rw [coeff_X_pow_mul',coeff_C]
  split_ifs <;> first | rfl | omega

theorem from_rec {r l : ℕ} {p : ℕ → Polynomial ℚ}
    (h : ∀ n, ∑ i ∈ range (r+1), (p i).eval (↑(n+i:ℕ))*seqP (n+i) = 0)
    (hl : ∀ i ∈ range (r+1), (p i).natDegree ≤ l) :
    poly (∑ k ∈ range (l+1),linPol r p k*values k) := by
  refine ⟨r,?_⟩
  intro m hm
  simp only [linPol,sum_mul,map_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (h (m-r))
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hl i hi)),sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,coeff_X_pow_mul',if_pos (by omega),coeff_C_mul,values,coeff_mk,
    show m-(r-i)=m-r+i by omega,mul_assoc]
  rfl

theorem index_polys (h : IsPRecursive seqP) :
    ∃ (l : ℕ) (p : ℕ → PS), 1 ≤ l ∧ p l ≠ 0 ∧ (∀ k, poly (p k)) ∧
      poly (∑ k ∈ range (l+1),p k*values k) := by
  obtain ⟨r,b,hb,h⟩ := h
  let p := fun i : ℕ => (Polynomial.X*b i).comp (Polynomial.X-Polynomial.C (i:ℚ))
  obtain ⟨i,hi,hl⟩ := exists_max_image (range (r+1)) (fun i => (p i).natDegree)
    ⟨r,mem_range.mpr (by omega)⟩
  have hp : 1 ≤ (p i).natDegree := by
    apply le_trans _ (hl r (mem_range.mpr (by omega)))
    simp only [p,Polynomial.natDegree_comp,Polynomial.natDegree_X_sub_C,mul_one,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hb,Polynomial.natDegree_X]
    omega
  refine ⟨_,linPol r p,hp,linPol_ne (Nat.le_of_lt_succ (mem_range.mp hi)) ?_,
    linPol_poly r p,from_rec ?_ hl⟩
  · rw [Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero]
    intro he;rw [he,Polynomial.natDegree_zero] at hp;omega
  intro n
  refine Eq.trans ?_ (show (n:ℚ)*(∑ i ∈ range (r+1), (b i).eval (n:ℚ)*seqP (n+i))=0 from
    by rw [h,mul_zero])
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by simp [p,Polynomial.eval_comp,mul_assoc])

def system (l : ℕ) : Option (Fin l) → PS
  | none => 1
  | some k => moments k.val

theorem from_shift (h : IsPRecursive seqP) :
    ∃ (l : ℕ) (M : PS) (r : Option (Fin l) → PS), 1 ≤ l ∧ M≠0 ∧ poly M ∧
      (∀ i, poly (r i)) ∧ M*moments l=∑ i, r i * system l i := by
  obtain ⟨l,p,hl,hn,hp,hq⟩ := index_polys h
  let q := ∑ k ∈ range (l+1),p k*values k
  obtain ⟨b,hb,hb',hr⟩ := plug_poly hq
  obtain ⟨c,hc,hc',hs⟩ := clear_all (fun i : Fin (l+1) => p i.val) (fun i => hp _)
  have hpc (i : ℕ) (hi : i ≤ l) : poly (c*plug (p i)) := hs ⟨i,by omega⟩
  let r : Option (Fin l) → PS := fun i =>
    match i with
    | none => c*(b*plug q)
    | some k => 0-b*(c*plug (p k.val))
  refine ⟨l,b*(c*plug (p l)),r,hl,mul_ne_zero hb (mul_ne_zero hc (plug_ne hn)),
    hb'.mul (hpc _ le_rfl),?_,?_⟩
  · rintro (_|k)
    · exact hc'.mul hr
    · exact poly_zero.sub (hb'.mul (hpc _ k.isLt.le))
  rw [Fintype.sum_option]
  simp only [r,system,mul_one,zero_sub,neg_mul,Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => b*(c*plug (p k))*moments k)]
  have he : plug q=(∑ j ∈ range l, plug (p j)*moments j)+plug (p l)*moments l := by
    simp only [q,sum_range_succ,map_add,map_mul,map_sum,moments]
  rw [he,show (∑ j ∈ range l, b*(c*plug (p j))*moments j)=
      b*c*(∑ j ∈ range l, plug (p j)*moments j) by
    rw [mul_sum];exact sum_congr rfl fun j _ => by ring]
  ring

theorem prec_system (h : IsPRecursive seqP) :
    ∃ (l : ℕ) (Q : PS) (P : Option (Fin l) → Option (Fin l) → PS),
      1 ≤ l ∧ differential (system l) Q P := by
  obtain ⟨l,M,r,hl,hM,pm,pr,he⟩ := from_shift h
  have e (i : Option (Fin l)) :
      ∃ p : Option (Fin l) → PS, (∀ j, poly (p j)) ∧
      (M*plus)*eul (system l i)=∑ j, p j*system l j := by
    cases i with
    | none => exact ⟨fun _ => 0,fun _ => poly_zero,by simp [system,eul]⟩
    | some i =>
      rw [system,mul_assoc,moments_next,mul_left_comm M]
      by_cases hi : i.val+1 < l
      · let j := some (⟨i.val+1,hi⟩ : Fin l)
        refine ⟨fun k => if j=k then 2*minus*M else 0,?_,?_⟩
        · intro k;dsimp only;split
          · exact (poly_two.mul minus_poly).mul pm
          · exact poly_zero
        simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,mul_assoc]
        rfl
      · rw [show i.val+1=l by omega,he,mul_sum]
        exact ⟨fun j => 2*minus*r j,fun j => (poly_two.mul minus_poly).mul (pr _),
          sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm⟩
  choose P hp hp' using e
  exact ⟨l,M*plus,P,hl,mul_ne_zero hM plus_ne,pm.mul plus_poly,hp,hp'⟩

theorem via_square (hd : d≠0) (hD : poly (d^2))
    (hh : along d (toQ Hser)) : ¬ IsPRecursive seqP := by
  intro h
  obtain ⟨l,Q,P,hl,hv⟩ := prec_system h
  refine no_mer_alg hv hD ?_ (some ⟨0,hl⟩) moments_zero
  rintro (_|i)
  · exact along.of_good good_one
  · exact moments_along hd hD (by rwa [moments_zero]) i.val

end Arithmetic

/- Diagonal levels and angular coefficients. The angular recurrence has a
   finite difference part and a remainder with a high power of the variable. -/

namespace Layers
open Arithmetic
def q0 : S := T^2
def Den : S := (1-q0)^2*(1-q0^2)
def E : S := Den*(1-q0^2)
abbrev F := ℕ → ℕ → S
def size (x : Idx) := x.1+x.2
def W (x : Idx) := T^(3*size x)*V0 x
def rowSum {A : Type} [AddCommMonoid A] (n : ℕ) (f : Idx → A) :=
  ∑ i ∈ range (n+1), f (i,n-i)
def step (g : ℕ) : S :=
  if g=0 then q0^6 else if g=1 then -2*q0^4*(1+q0) else
  if g=2 then q0^2+4*q0^3+q0^4 else if g=3 then -2*q0*(1+q0) else 1
def deps (n g : ℕ) := n+g-2
def wtG (n g : ℕ) : S := if 2 ≤ n+g then step g else 0
def small (x y : Idx) := min (x.1+y.1) (x.2+y.2)

theorem W_swap (x : Idx) : W x.swap=W x := by
  simp only [W,size,Prod.fst_swap,Prod.snd_swap,v_symm,add_comm]

theorem row_swap {A : Type} [AddCommMonoid A] (n : ℕ) (f : Idx → A) :
    rowSum n (fun i => f i.swap)=rowSum n f := by
  unfold rowSum
  rw [←sum_range_reflect (fun i => f (i,n-i)) (n+1)]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  simp only [Prod.swap_prod_mk,Nat.add_sub_cancel,show n-(n-i)=i by omega]
theorem row_congr {A : Type} [AddCommMonoid A] {n : ℕ} {f g : Idx → A}
    (h : ∀ i, size i=n → f i=g i) : rowSum n f=rowSum n g := by
  apply sum_congr rfl
  intro i hi
  exact h _ (by simp [size];simp at hi;omega)
theorem row_mem (n : ℕ) (x : Idx) (hx : size x=n) :
    x.1 ∈ range (n+1) ∧ (x.1,n-x.1)=x := by
  rcases x with ⟨i,j⟩
  simp [size] at *
  omega
theorem step_eq {N M g : ℕ} (hg : g < 5) (h : M+2=N+g) :
    T^(3*N)*q0*coeffBand (Nat.dist N M)=step g*T^(3*M) := by
  rw [show Nat.dist N M=Nat.dist 2 g by simp only [Nat.dist];omega]
  interval_cases g <;> norm_num [step,coeffBand,q0,Nat.dist]
  all_goals first
    | rw [show 3*N=3*M+6 by omega,pow_add]; ring
    | rw [show 3*N=3*M+3 by omega,pow_add]; ring
    | rw [show N=M by omega]; ring
    | rw [show 3*M=3*N+3 by omega,pow_add]; ring
    | rw [show 3*M=3*N+6 by omega,pow_add]; ring

def packed (N : ℕ) := ((range 5).filter (fun g => 2 ≤ N+g)).sigma
  (fun g => range (deps N g+1))
def unpack (N : ℕ) (p : Σ _ : ℕ, ℕ) : Idx := (p.2,deps N p.1-p.2)
theorem packed_iff {N g i : ℕ} :
    (⟨g,i⟩ : Σ _ : ℕ, ℕ) ∈ packed N ↔ g<5 ∧ 2 ≤ N+g ∧ i ≤ deps N g := by
  simp only [packed,mem_sigma,mem_filter,mem_range]
  omega
theorem unpack_size {N : ℕ} {p : Σ _ : ℕ, ℕ} (h : p ∈ packed N) :
    size (unpack N p)+2=N+p.1 := by
  rcases p with ⟨g,i⟩
  rw [packed_iff] at h
  simp only [size,unpack,deps] at *
  omega
def bandTerm (x y : Idx) := coeffBand (Nat.dist (size x) (size y)) *
  q0^(small x y)*V0 y

theorem packed_sum (x : Idx) {f : Idx → S}
    (hf : ∀ y, 2 < Nat.dist (size x) (size y) → f y=0) :
    (∑' y, f y) = ∑ g ∈ (range 5).filter (fun g => 2 ≤ size x+g),
      rowSum (deps (size x) g) f := by
  let N := size x
  rw [tsum_eq_sum (s:=(packed N).image (unpack N))]
  · rw [sum_image]
    · unfold packed rowSum unpack
      rw [sum_sigma]
    · rintro ⟨g,i⟩ ha ⟨g',i'⟩ hb e
      have he := unpack_size ha
      have hf := unpack_size hb
      rw [e] at he
      have hi := congrArg Prod.fst e
      simp only [unpack] at hi
      simp only at he hf
      congr <;> omega
  · rintro ⟨i,j⟩ h
    apply hf
    by_contra! he
    apply h
    have hh : i+j+2 ≥ N ∧ i+j ≤ N+2 := by
      change Nat.dist N (i+j) ≤ 2 at he
      simp only [Nat.dist] at he;omega
    refine mem_image.mpr ⟨⟨i+j+2-N,i⟩,packed_iff.mpr ?_,?_⟩
    · unfold deps;omega
    · change (i,N+(i+j+2-N)-2-i)=(i,j);congr 1;omega

def segment (x : Idx) (M : ℕ) :=
  rowSum M (fun y => q0^(small x y)*W y)
theorem band_pack (x : Idx) :
    T^(3*size x)*q0*(∑' y, bandTerm x y) =
      ∑ g ∈ range 5, wtG (size x) g*segment x (deps (size x) g) := by
  rw [packed_sum x, mul_sum]
  · simp only [wtG,ite_mul,zero_mul,←sum_filter]
    apply sum_congr rfl
    intro g hg
    obtain ⟨hg,hg'⟩ := mem_filter.mp hg
    have hl := mem_range.mp hg
    unfold segment rowSum
    rw [mul_sum,mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    let y : Idx := (i,deps (size x) g-i)
    have e : size y+2=size x+g := unpack_size (p:=⟨g,i⟩)
      (packed_iff.mpr ⟨hl,hg',Nat.le_of_lt_succ (mem_range.mp hi)⟩)
    change T^(3*size x)*q0*bandTerm x y=step g*(q0^(small x y)*W y)
    unfold bandTerm W
    linear_combination q0^(small x y)*V0 y*step_eq hl e
  intro y hy
  unfold bandTerm coeffBand
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),zero_mul,zero_mul]

theorem strip_term (x y : Idx) :
    V0 y*strip x y = bandTerm x y +
    (if y=x.swap then q0^(size x)*(T^2-T^6)*V0 y else 0) -
    (if y=0 then T^6*e₀ x*V0 y else 0) := by
  have hp : x.1=y.2 ∧ y.1=x.2 ↔ y=x.swap := by
    simp [Prod.ext_iff,eq_comm,and_comm]
  have he : min (x.1+y.1) (y.2+x.2)=small x y := by rw [add_comm y.2 x.2];rfl
  simp only [strip,reframe,dig,Δ,he,hp,bandTerm,size,q0,←pow_mul,add_comm y.2 y.1]
  have h0 : e₀ y=(if y=0 then 1 else 0) := rfl
  rw [h0]
  by_cases h : y=x.swap
  · have h' : small x y=x.1+x.2 := by rw [h];simp [small,add_comm]
    rw [h']
    split_ifs <;> try contradiction
    all_goals ring
  rw [if_neg h,if_neg h];split_ifs <;> ring

theorem strip_sum (x : Idx) : act strip V0 x =
    (∑' y, bandTerm x y)+q0^(size x)*(T^2-T^6)*V0 x - T^6*e₀ x*V0 0 := by
  let a := fun y => if y=x.swap then q0^(size x)*(T^2-T^6)*V0 y else 0
  let b := fun y => if y=0 then T^6*e₀ x*V0 y else 0
  have ha : Summable a := summable_of_ne_finset_zero (s:={x.swap})
    (fun y hy => if_neg (by simpa using hy))
  have hb : Summable b := summable_of_ne_finset_zero (s:={0})
    (fun y hy => if_neg (by simpa using hy))
  have ht : Summable (bandTerm x) := by
    exact ((V_decay.smul (fun y => coeffBand (Nat.dist (size x) (size y)) *
      q0^(small x y))).sum).congr fun i => mul_comm _ _
  have he : act strip V0 x=∑' y, (bandTerm x y+a y-b y) := tsum_congr (strip_term x)
  rw [he,(ht.add ha).tsum_sub hb,ht.tsum_add ha,tsum_eq_single (f:=a) x.swap
    (fun y hy => if_neg hy),tsum_eq_single (f:=b) 0 (fun y hy => if_neg hy)]
  simp [a,b,v_symm]

theorem scaled_step (x : Idx) :
    Den*W x=(1-q0^2)*(1+q0)*q0*e₀ x - q0^4*e₀ x*W 0 +
      (∑ g ∈ range 5,wtG (size x) g*segment x (deps (size x) g)) +
        q0^(size x)*q0^2*(1-q0^2)*W x := by
  have h := layer_step x
  rw [strip_sum] at h
  have hc : (1-T^2)^2*R^2=1 := by rw [←mul_pow,mul_comm (1-T^2),Rq,one_pow]
  have he : T^(3*size x)*e₀ x=e₀ x := by
    by_cases h' : x=0 <;> simp [e₀,h',size]
  rw [←band_pack,W,W,show size 0=0 by rfl]
  unfold Den q0 at *
  have h' := congrArg ((1-T^2)^2 * ·) h
  simp only [show ∀ a b : S,(1-T^2)^2*(a*R^2*b)=a*b by
    intros a b;linear_combination a*b*hc] at h'
  linear_combination T^(3*size x)*h' +
    ((1-T^4)*(1+T^2)*T^2 - T^8*V0 0)*he +
    (1-T^4)*(1+T^2)*T^2*(T^(3*size x)*e₀ x)*hc

section Geometric
variable {A : Type} [CommRing A]
def plusOne (g : ℕ) := if g<2 then 1 else 0
def delta (g : ℕ) := g+2*plusOne g-2
def cap (p v : A) (g : ℕ) :=
  ((v-1)*p^(delta g)+(1-p^2*v))*v^(plusOne g)
theorem boundary_split (p v : A) {N k l g : ℕ} (hg : g<5) (hm : k+l+2=N+g) :
    (∑ i ∈ range (N+1), (p*v)^i*p^min (i+k) (N-i+l)) =
    p^(N+l)*(∑ i ∈ range (N+1),v^i)+
      (p^k*(∑ i ∈ range (l+plusOne g),(p^2*v)^i) -
       p^(N+l)*(∑ i ∈ range (l+plusOne g),v^i)) := by
  let h := l+plusOne g
  let f (i : ℕ) := p^k*(p^2*v)^i-p^(N+l)*v^i
  have he (i : ℕ) : p^k*(p^2*v)^i=p^(k+2*i)*v^i := by
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_add]
  have hh : h ≤ N+2 := by unfold h plusOne;split_ifs <;> omega
  have hk : ∑ i ∈ range h, f i = ∑ i ∈ range (N+1), if i<h then f i else 0 := by
    by_cases ht : h ≤ N+1
    · rw [←sum_filter,show ((range (N+1)).filter (fun i => i<h))=range h by
        ext i;simp;omega]
    have hw : h=N+2 := by omega
    have h0 : k+2*(N+1)=N+l := by unfold h plusOne at hw;split_ifs at hw <;> omega
    rw [hw,sum_range_succ,show f (N+1)=0 from by unfold f;rw [he,h0,sub_self],add_zero]
    exact sum_congr rfl fun i hi => (if_pos (by simp at hi;omega)).symm
  rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
  change _=(∑ i ∈ range (N+1),p^(N+l)*v^i)+∑ i ∈ range h, f i
  rw [hk,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [mul_pow,mul_right_comm,←pow_add]
  by_cases hd : i < h
  · have hm' : i+min (i+k) (N-i+l)=k+2*i := by
      unfold h plusOne at hd;split_ifs at hd <;> omega
    rw [if_pos hd,hm'];unfold f;rw [he];ring
  · have hm' : i+min (i+k) (N-i+l)=N+l := by
      unfold h plusOne at hd;split_ifs at hd <;> omega
    rw [if_neg hd,hm',add_zero]

theorem boundary_geom (p v : A) {N k l g : ℕ} (hg : g<5) (hm : k+l+2=N+g) :
    (v-1)*(1-p^2*v)*(∑ i ∈ range (N+1), (p*v)^i*p^min (i+k) (N-i+l)) =
      (v-1)*p^k+p^N*(v^(N+1)*(1-p^2*v)*p^l-cap p v g*(p*v)^l) := by
  have h : p^k*(p^2*v)^(l+plusOne g)=p^N*p^(delta g)*v^(plusOne g)*(p*v)^l := by
    rw [mul_pow,mul_pow,←pow_mul,←mul_assoc,←pow_add,←pow_add,
      show k+2*(l+plusOne g)=(N+delta g)+l by
        unfold delta plusOne;split <;> omega,pow_add,pow_add v]
    ring
  rw [boundary_split p v hg hm]
  unfold cap
  linear_combination
    ((1-p^2*v)*p^(N+l))*mul_geom_sum v (N+1)
    + (v-1)*p^k*mul_neg_geom_sum (p^2*v) (l+plusOne g)
    - (1-p^2*v)*p^(N+l)*mul_geom_sum v (l+plusOne g)
    - (v-1)*h
end Geometric

abbrev Aux := PowerSeries S
abbrev J : S →+* Aux := PowerSeries.C
def V : Aux := 1+X
def ang (N : ℕ) := rowSum N (fun x => (J q0*V)^x.1*J (W x))
def edge (N : ℕ) := rowSum N (fun x => q0^x.1*W x)

theorem row_J (n : ℕ) (f : Idx → S) : J (rowSum n f)=rowSum n (fun x => J (f x)) :=
  map_sum _ _ _
theorem row_mul (n : ℕ) (f : Idx → Aux) (p : Aux) :
    p*rowSum n f=rowSum n (fun x => p*f x) := mul_sum _ _ _
theorem row_flip_J (n : ℕ) (f : ℕ → Aux) :
    rowSum n (fun x => f x.2*J (W x))=rowSum n (fun x => f x.1*J (W x)) := by
  rw [←row_swap n (fun x => f x.1*J (W x))]
  simp only [Prod.fst_swap,W_swap]

theorem seg_angular (N g : ℕ) (hg : g<5) (hN : 2 ≤ N+g) :
    (V-1)*(1-J q0^2*V)*rowSum N
      (fun x => (J q0*V)^x.1*J (segment x (deps N g))) =
    (V-1)*J (edge (deps N g)) + J q0^N*
      (V^(N+1)*(1-J q0^2*V)*J (edge (deps N g))-
      cap (J q0) V g*ang (deps N g)) := by
  let m := deps N g
  have e : rowSum N (fun x => (J q0*V)^x.1*J (segment x m)) =
      rowSum m (fun y => (∑ i ∈ range (N+1),
        (J q0*V)^i*J q0^min (i+y.1) (N-i+y.2))*J (W y)) := by
    simp only [segment,rowSum,small,map_sum,map_mul,map_pow,mul_sum,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]
  rw [e,row_mul]
  have h (y : Idx) (hy : size y=m) : y.1+y.2+2=N+g := by
    unfold size at hy;unfold m deps at hy;omega
  refine (row_congr (g:=fun y =>
    ((V-1)*J q0^y.1+J q0^N*(V^(N+1)*(1-J q0^2*V)*J q0^y.2-
      cap (J q0) V g*(J q0*V)^y.2))*J (W y)) (fun y hy => ?_)).trans ?_
  · rw [←mul_assoc,boundary_geom _ _ hg (h y hy)]
  have h1 := row_flip_J m (fun i => J q0^i)
  have h2 := row_flip_J m (fun i => (J q0*V)^i)
  simp only [rowSum] at h1 h2
  simp only [rowSum,edge,ang,map_sum,map_mul,map_pow,add_mul,sub_mul,mul_assoc,sum_add_distrib,
    sum_sub_distrib,←mul_sum,h1,h2,m]

def source (N : ℕ) : S := if N=0 then (1-q0^2)*(1+q0)*q0-q0^4*W 0 else 0
def localOp (N : ℕ) := q0^N*q0^2*(1-q0^2)
def control (N : ℕ) := ∑ g ∈ range 5,wtG N g*edge (deps N g)
def deltaAng (N : ℕ) := ∑ g ∈ range 5, J (wtG N g)*cap (J q0) V g*ang (deps N g)
def segAng (N g : ℕ) := rowSum N (fun x => (J q0*V)^x.1*J (segment x (deps N g)))

theorem step_source (N : ℕ) {x : Idx} (h : size x=N) :
    Den*W x = source N + (∑ g ∈ range 5,wtG N g*segment x (deps N g))+localOp N*W x := by
  rw [scaled_step,h,source,localOp]
  by_cases hx : N=0
  · have h0 : x=0 := by simp [size,Prod.ext_iff] at *;omega
    simp [h0,hx,e₀]
  have h0 : x≠0 := fun e => hx (by rw [←h,e];rfl)
  simp [hx,h0,e₀]

theorem ang_step (N : ℕ) :
    J Den*ang N = J (source N)+(∑ g ∈ range 5,J (wtG N g)*segAng N g)+J (localOp N)*ang N := by
  have h (i : ℕ) (hi : i ∈ range (N+1)) :
      J Den*((J q0*V)^i*J (W (i,N-i))) =
      (J q0*V)^i*J (source N)+
        (∑ g ∈ range 5, J (wtG N g)*((J q0*V)^i*J (segment (i,N-i) (deps N g)))) +
        J (localOp N)*((J q0*V)^i*J (W (i,N-i))) := by
    rw [mul_left_comm,←map_mul,step_source N (by simp [size];simp at hi;omega),map_add,
      map_add,map_sum,mul_add,mul_add,mul_sum]
    simp only [map_mul,mul_left_comm]
  have he : (∑ i ∈ range (N+1), (J q0*V)^i*J (source N)) = J (source N) := by
    by_cases hn : N=0
    · simp [hn]
    simp [source,hn]
  unfold ang rowSum segAng
  rw [mul_sum,sum_congr rfl h,sum_add_distrib,sum_add_distrib,he,
    sum_comm (s:=range (N+1)) (t:=range 5)]
  simp only [rowSum,mul_sum]

theorem ang_eq (N : ℕ) :
    J Den*((V-1)*(1-J q0^2*V))*ang N =
      (V-1)*J (control N) + (V-1)*(1-J q0^2*V)*J (source N)
      + J q0^N*(V^(N+1)*(1-J q0^2*V)*J (control N)-deltaAng N+
        J q0^2*(1-J q0^2)*((V-1)*(1-J q0^2*V))*ang N) := by
  let P := (V-1)*(1-J q0^2*V)
  have h : P*(∑ g ∈ range 5, J (wtG N g)*segAng N g) =
      (V-1)*J (control N) + J q0^N*(V^(N+1)*(1-J q0^2*V)*J (control N)-deltaAng N) := by
    simp only [control,deltaAng,mul_sum,mul_sub,map_sum,map_mul,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro g hg
    by_cases hN : 2 ≤ N+g
    · unfold P;rw [mul_left_comm,segAng,seg_angular _ _ (mem_range.mp hg) hN]
      ring
    simp [wtG,hN]
  unfold P at h
  rw [mul_comm (J Den),mul_assoc,ang_step,mul_add,mul_add,h,localOp]
  simp only [map_mul,map_sub,map_one,map_pow]
  ring

def Y (N a : ℕ) := coeff a (ang N)
def back (x : F) (N a : ℕ) := if a=0 then 0 else x N (a-1)
def flux (x : F) (N : ℕ) := ∑ g ∈ range 5, wtG N g*x (deps N g) 0
def c₁ (g : ℕ) : S := q0^(delta g)-q0^2+(1-q0^2)*↑(plusOne g)
def c₂ (g : ℕ) : S := (q0^(delta g)-q0^2)*↑(plusOne g)
def mix (x : F) (N a g : ℕ) := (1-q0^2)*x (deps N g) (a+1)
    + c₁ g*x (deps N g) a + c₂ g*back x (deps N g) a
def comb (N a : ℕ) : S :=
    (1-q0^2)*(↑((N+1).choose (a+1))) - q0^2*↑((N+1).choose a)
def err (x : F) (N a : ℕ) :=
    comb N a*flux x N - (∑ g ∈ range 5, wtG N g*mix x N a g) +
      q0^2*(1-q0^2)*((1-q0^2)*x N a-q0^2*back x N a)

theorem V_coeff (n i : ℕ) : coeff i (V^n)=(n.choose i:S) := by
  rw [V,add_comm,add_pow,map_sum]
  by_cases hi : i ≤ n
  · rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · rw [one_pow,mul_one,←map_natCast (PowerSeries.C (R:=S)),coeff_mul_C,
        coeff_X_pow,if_pos rfl,one_mul]
    intro j _ hj
    rw [one_pow,mul_one,←map_natCast (PowerSeries.C (R:=S)),coeff_mul_C,
      coeff_X_pow,if_neg (Ne.symm hj),zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    apply sum_eq_zero
    intro j hj
    simp only [mem_range] at hj
    rw [one_pow,mul_one,←map_natCast (PowerSeries.C (R:=S)),coeff_mul_C,
      coeff_X_pow,if_neg (by omega),zero_mul]

theorem Y_eq (N a : ℕ) :
    Y N a = rowSum N (fun x => q0^x.1*↑(x.1.choose a)*W x) := by
  rw [Y,ang,rowSum,map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [mul_pow,←map_pow,coeff_mul_C,coeff_C_mul,V_coeff]
theorem Y_zero (N : ℕ) : Y N 0=edge N := by simp [Y_eq,edge]
theorem Y_last (N a : ℕ) (h : N < a) : Y N a=0 := by
  rw [Y_eq,rowSum]
  apply sum_eq_zero
  intro i hi
  simp only [mem_range] at hi
  simp only [Nat.choose_eq_zero_of_lt (show i<a by omega),Nat.cast_zero,mul_zero,zero_mul]
theorem Y_div (N a : ℕ) : (X:S)^(3*N) ∣ Y N a := by
  rw [Y_eq,rowSum]
  apply Finset.dvd_sum
  intro i hi
  simp only [mem_range] at hi
  apply dvd_mul_of_dvd_right
  rw [W,size,show i+(N-i)=N by omega]
  exact dvd_mul_right _ _
theorem edge_zero : Y 0 0=V0 0 := by
  rw [Y_zero,edge,rowSum]
  simp [W,size,show ((0,0):Idx)=0 by rfl]

def dng : Aux := (V-1)*(1-J q0^2*V)
theorem dng_eq : dng=J (1-q0^2)*X-J (q0^2)*X^2 := by
  simp only [dng,V,map_sub,map_one,map_pow];ring
theorem cap_eq (g : ℕ) :
    cap (J q0) V g = J (1-q0^2)+J (c₁ g)*X+J (c₂ g)*X^2 := by
  unfold cap c₁ c₂
  have h : V^(plusOne g)=1+J (↑(plusOne g))*X := by
    unfold plusOne V;split <;> simp
  rw [h,V]
  simp only [map_sub,map_add,map_pow,map_one,map_mul,map_natCast]
  ring
theorem lag_coeff (N a : ℕ) : coeff (a+1) (X^2*ang N)=back Y N a := by
  unfold Layers.back
  rw [coeff_X_pow_mul']
  split_ifs <;> try omega
  all_goals simp [Y,show a+1-2=a-1 by omega]
theorem dng_coeff (N a : ℕ) :
    coeff (a+1) (dng*ang N)=(1-q0^2)*Y N a-q0^2*back Y N a := by
  rw [dng_eq,sub_mul,mul_assoc,mul_assoc,map_sub,coeff_C_mul,coeff_C_mul,lag_coeff,
    coeff_succ_X_mul];rfl
theorem srcC (a : ℕ) : coeff (a+1) dng =
    (if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0) := by
  rw [dng_eq,map_sub,coeff_C_mul,coeff_C_mul,coeff_X,coeff_X_pow]
  split_ifs <;> try omega
  all_goals ring
theorem deltaC (N a : ℕ) : coeff (a+1) (deltaAng N) =
    ∑ g ∈ range 5,wtG N g*mix Y N a g := by
  rw [deltaAng,map_sum]
  apply sum_congr rfl
  intro g _
  rw [mul_assoc,coeff_C_mul,cap_eq,add_mul,add_mul,mul_assoc,mul_assoc,
    map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,lag_coeff,coeff_succ_X_mul]
  rfl
theorem boxC (N a : ℕ) :
    coeff (a+1) (V^(N+1)*(1-J q0^2*V))=comb N a := by
  have h : V^(N+1)*(1-J q0^2*V)=J (1-q0^2)*V^(N+1)-
      J (q0^2)*(X*V^(N+1)) := by
    simp only [V,map_sub,map_pow,map_one]
    ring
  rw [h,map_sub,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,V_coeff,V_coeff];rfl

theorem angular (N a : ℕ) :
    Den*((1-q0^2)*Y N a-q0^2*back Y N a) =
      (if a=0 then flux Y N else 0) +
      ((if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0))*source N +
      q0^N * err Y N a := by
  have e := congrArg (coeff (a+1)) (ang_eq N)
  have h : (V-1)=(X:Aux) := by simp [V]
  have hu : control N=flux Y N := by simp only [control,flux,Y_zero]
  change coeff _ (J Den*dng*ang N) =
    coeff _ ((V-1)*J (control N)+ dng*J (source N)+J q0^N*
      (V^(N+1)*(1-J q0^2*V)*J (control N)-deltaAng N+
        J q0^2*(1-J q0^2)*dng*ang N)) at e
  rw [h,hu,mul_assoc (J Den),mul_assoc _ dng,
    show J q0^2*(1-J q0^2)=J (q0^2*(1-q0^2)) by rw [map_mul,map_sub,map_one,map_pow],
    ←map_pow J q0 N] at e
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_C,dng_coeff,srcC,boxC,deltaC,coeff_X,
    Nat.add_eq_right,ite_mul,zero_mul,one_mul] at e
  exact e

def geoInv (n : ℕ) : S := invOfUnit (1-X^n) 1
theorem gi (n : ℕ) (hn : n ≠ 0) : geoInv n*(1-T^n)=1 :=
  invOfUnit_mul _ _ (by simp [T,zero_pow hn])
def Ginv := (geoInv 2)^2*(geoInv 4)^2
theorem ge : Ginv*E=1 := by
  have h : geoInv 4*(1-q0^2)=1 := by unfold q0;rw [←pow_mul];exact gi 4 (by decide)
  have h' : geoInv 2*(1-q0)=1 := gi _ (by decide)
  calc
    Ginv*E=(geoInv 2*(1-q0))^2*(geoInv 4*(1-q0^2))^2 := by unfold Ginv E Den;ring
    _ = _ := by rw [h,h'];norm_num
theorem en : E≠0 := by intro h;have e := ge;rw [h,mul_zero] at e;exact zero_ne_one e

theorem flux_ge (x : F) (n : ℕ) : flux x (n+2)=∑ g ∈ range 5, step g*x (n+g) 0 := by
  unfold flux
  apply sum_congr rfl
  intro g _
  rw [wtG,if_pos (by omega),deps,show n+2+g-2=n+g by omega]
theorem forward (n : ℕ) : Y (n+4) 0 =
    E*Y (n+2) 0 - (∑ g ∈ range 4,step g*Y (n+g) 0)-q0^(n+2)*err Y (n+2) 0 := by
  have h := angular (n+2) 0
  rw [flux_ge Y n,sum_range_succ,show step 4=1 by simp [step]] at h
  simp only [Layers.back,source,↓reduceIte,Nat.succ_ne_zero,zero_add,mul_zero,
    add_zero,sub_zero,one_mul] at h
  unfold E
  linear_combination -h
theorem upward (N a : ℕ) (hN : 2 ≤ N) : Y N (a+1)=
    (Ginv*Den*q0^2)*Y N a + Ginv*(q0^N*err Y N (a+1)) := by
  have h := angular N (a+1)
  rw [source,if_neg (show N ≠ 0 by omega)] at h
  simp only [Layers.back,Nat.succ_ne_zero,↓reduceIte,mul_zero,zero_add,Nat.add_sub_cancel] at h
  have he := ge
  unfold E at he
  linear_combination Ginv*h-Y N (a+1)*he

abbrev Grid := ℕ → ℕ → S
def high (x : Grid) (N a : ℕ) : S :=
  if a=0 then E*x (N-2) 0 - (∑ g ∈ range 4,step g*x (N-4+g) 0)-
    q0^(N-2)*err x (N-2) 0
  else (Ginv*Den*q0^2)*x N (a-1)+Ginv*(q0^N*err x N a)
theorem Y_high {N : ℕ} (hN : 4 ≤ N) (a : ℕ) : Y N a=high Y N a := by
  cases a with
  | zero =>
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hN
    subst N
    rw [high,if_pos rfl,add_comm 4 n,show n+4-2=n+2 by omega,Nat.add_sub_cancel]
    exact forward n
  | succ a => exact upward _ _ (by omega)

/- A weighted sum of absolute coefficients on a smaller disk. -/

def amount (r : ℝ) (f : S) (i : ℕ) : ℝ := |(↑(coeff i f : ℤ):ℝ)| * r^i
def cost (r : ℝ) (f : S) (B : ℝ) :=
  0 ≤ r ∧ ∀ n, ∑ i ∈ range n, amount r f i ≤ B
section Bounds
variable {r B C D : ℝ} {a b : S}
theorem nonneg (hr : 0 ≤ r) (a : S) (j : ℕ) : 0 ≤ amount r a j := by
  unfold amount;positivity
theorem cost.le (h : cost r a B) (hc : B ≤ C) : cost r a C :=
  ⟨h.1,fun j => (h.2 j).trans hc⟩
theorem cost.nn (h : cost r a B) : 0 ≤ B := by simpa using h.2 0
theorem cost.sum (h : cost r a B) : Summable (amount r a) :=
  summable_of_sum_range_le (nonneg h.1 _) h.2
theorem cost.tsum (h : cost r a B) : ∑' i, amount r a i ≤ B :=
  Real.tsum_le_of_sum_range_le (nonneg h.1 _) h.2
theorem cost.add (h : cost r a B) (h' : cost r b C) : cost r (a+b) (B+C) := by
  refine ⟨h.1,fun n => le_trans ?_ (add_le_add (h.2 n) (h'.2 n))⟩
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [amount,map_add,Int.cast_add,←add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg h.1 _)
theorem cost.neg (h : cost r a B) : cost r (-a) B := by simpa [cost,amount] using h
theorem cost.sub (h : cost r a B) (h' : cost r b C) : cost r (a-b) (B+C) := by
  rw [sub_eq_add_neg];exact h.add h'.neg
theorem cost.mul (h : cost r a B) (h' : cost r b C) : cost r (a*b) (B*C) := by
  have hi : (∑' i, amount r a i)*(∑' i, amount r b i) ≤ B*C :=
    mul_le_mul h.tsum h'.tsum (tsum_nonneg (nonneg h.1 _)) h.nn
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.sum.norm h'.sum.norm] at hi
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' h.sum.norm h.sum h'.sum.norm h'.sum
  refine ⟨h.1,fun n => le_trans ?_ (le_trans (hs.sum_le_tsum (range n) ?_) hi)⟩
  · apply sum_le_sum
    intro i _
    unfold amount
    rw [coeff_mul,Int.cast_sum]
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg h.1 i)).trans
    rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Int.cast_mul,abs_mul,←he,pow_add]
    exact le_of_eq (by ring)
  · exact fun _ _ => sum_nonneg fun _ _ => mul_nonneg (nonneg h.1 _ _) (nonneg h.1 _ _)
theorem cost_zero (hr : 0 ≤ r) : cost r 0 0 := ⟨hr,by simp [amount]⟩
theorem cost_nat (hr : 0 ≤ r) (n : ℕ) : cost r (n:S) (n:ℝ) := by
  refine ⟨hr,fun j => ?_⟩
  cases j with
  | zero => simp
  | succ j =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [amount]
    intro i _ hi
    simp only [amount,←map_natCast (PowerSeries.C (R:=ℤ)),coeff_C,if_neg hi,
      Int.cast_zero,abs_zero,zero_mul]

theorem cost_one (hr : 0 ≤ r) : cost r 1 1 := by simpa using cost_nat hr 1
theorem cost_X (hr : 0 ≤ r) (n : ℕ) : cost r (T^n) (r^n) := by
  refine ⟨hr,fun j => ?_⟩
  have he (i : ℕ) : amount r (T^n) i=if i=n then r^n else 0 := by
    simp only [amount,T,coeff_X_pow];split_ifs with hi <;> simp [*]
  simp_rw [he,sum_ite_eq',mem_range]
  split <;> first | exact le_rfl | positivity
theorem cost.pow (h : cost r a B) (n : ℕ) : cost r (a^n) (B^n) := by
  induction n with
  | zero => simp only [pow_zero];exact cost_one h.1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem cost_sum (l : Finset ι) {f : ι → S} (hr : 0 ≤ r)
    (h : ∀ i ∈ l, cost r (f i) B) : cost r (∑ i ∈ l, f i) (l.card*B) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty,card_empty,Nat.cast_zero,zero_mul];exact cost_zero hr
  | insert i l hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (↑l.card*B)]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem amount_eq (z : ℂ) (a : S) (n : ℕ) :
    amount ‖z‖ a n=‖term (castC (toQ a)) z n‖ := by
  rw [amount,term,norm_mul,norm_pow,castC_norm,toQ,coeff_map,Int.coe_castRingHom]
  simp only [←Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast,mul_comm]
theorem cost.slow (h : cost r a B) : slow r a := by
  intro z hz
  apply Summable.of_norm_bounded h.sum
  intro i
  rw [←amount_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (abs_nonneg _)
theorem cost_some {s : ℝ} (hr : 0 ≤ r) (hr' : r < s) (h : slow s a) :
    ∃ B, cost r a B := by
  have hs := (h (r:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr])).norm
  simp_rw [←amount_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hs
  exact ⟨_,hr,fun n => hs.sum_le_tsum _ (fun _ _ => nonneg hr _ _)⟩

theorem inv_cost (hr : 0 ≤ r) (hr' : r<1) (n : ℕ) (hn : n≠0) :
    ∃ M, cost r (geoInv n) M := by
  have ha (i : ℕ) : |(↑(coeff i (geoInv n) : ℤ):ℝ)| ≤ 1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have h := congrArg (coeff i) (gi n hn)
      rw [mul_sub,mul_one,mul_comm _ (T^n),map_sub,T,coeff_X_pow_mul',coeff_one] at h
      by_cases he : n ≤ i
      · rw [if_pos he,if_neg (by omega),sub_eq_zero] at h
        rw [h];exact ih _ (by omega)
      rw [if_neg he,sub_zero] at h
      rw [h];split <;> norm_num
  have hs := summable_geometric_of_lt_one hr hr'
  refine ⟨_,hr,fun j => le_trans ?_ (hs.sum_le_tsum (range j) (fun i _ => pow_nonneg hr i))⟩
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_left (pow_nonneg hr i) (ha i)
end Bounds

theorem poly_nat (n : ℕ) : poly (n:S) := by rw [←map_natCast (PowerSeries.C (R:=ℤ))];exact poly_const _
theorem p2 : poly (2:S) := by simpa using poly_nat 2
theorem p4 : poly (4:S) := by simpa using poly_nat 4
theorem pq : poly q0 := poly_X.pow 2
theorem pd : poly Den := ((poly_one.sub pq).pow 2).mul (poly_one.sub (pq.pow 2))
theorem pe : poly E := pd.mul (poly_one.sub (pq.pow 2))
theorem pstep (g : ℕ) : poly (step g) := by
  have h : poly (-(2:S)) := by simpa using (poly_zero (F:=ℤ)).sub p2
  unfold step
  split_ifs
  · exact pq.pow _
  · exact (h.mul (pq.pow _)).mul (poly_one.add pq)
  · exact ((pq.pow _).add (p4.mul (pq.pow _))).add (pq.pow _)
  · exact (h.mul pq).mul (poly_one.add pq)
  · exact poly_one
theorem pc₁ (g : ℕ) : poly (c₁ g) :=
  ((pq.pow _).sub (pq.pow 2)).add ((poly_one.sub (pq.pow 2)).mul (poly_nat _))
theorem pc₂ (g : ℕ) : poly (c₂ g) :=
  ((pq.pow _).sub (pq.pow 2)).mul (poly_nat _)
structure Caps (r B : ℝ) : Prop where
  pos : 0 ≤ r
  big : 1 ≤ B
  sq : cost r (q0^2) B
  co : cost r (1-q0^2) B
  prod : cost r (q0^2*(1-q0^2)) B
  t : ∀ g < 5, cost r (step g) B
  l : ∀ g < 5, cost r (c₁ g) B
  s : ∀ g < 5, cost r (c₂ g) B
  e : cost r E B
  gi : cost r Ginv B
  up : cost r (Ginv*Den*q0^2) B

theorem get_caps (r : ℝ) (h : 0 < r) (h' : r < 1) : ∃ B, Caps r B := by
  obtain ⟨m,hm⟩ := inv_cost h.le h' 2 (by decide)
  obtain ⟨n,hn⟩ := inv_cost h.le h' 4 (by decide)
  have hg : cost r Ginv (m^2*n^2) := (hm.pow 2).mul (hn.pow 2)
  obtain ⟨d,hd⟩ := cost_some h.le h' (poly_slow pd)
  let l : Finset S := {q0^2,1-q0^2,q0^2*(1-q0^2),E} ∪
    ((range 5).image step ∪ (range 5).image c₁ ∪ (range 5).image c₂)
  have he (x : S) (hx : x∈l) : ∃ B, cost r x B := by
    apply cost_some h.le h'
    apply poly_slow
    simp only [l,mem_union,mem_insert,mem_singleton,mem_image] at hx
    rcases hx with (rfl|rfl|rfl|rfl)|((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)
    · exact pq.pow _
    · exact poly_one.sub (pq.pow _)
    · exact (pq.pow _).mul (poly_one.sub (pq.pow _))
    · exact pe
    · exact pstep _
    · exact pc₁ _
    · exact pc₂ _
  choose! b hb using he
  obtain ⟨K,hk⟩ := (l.finite_toSet.image b).bddAbove
  let B := max (max K 1) (max (m^2*n^2) (m^2*n^2*d*(r^2)^2))
  have hB (x : S) (hx : x∈l) : cost r x B :=
    (hb _ hx).le ((hk (Set.mem_image_of_mem _ hx)).trans (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨B,h.le,le_trans (le_max_right K 1) (le_max_left _ _),
    hB _ (by simp [l]),hB _ (by simp [l]),hB _ (by simp [l]),?_,?_,?_,hB _ (by simp [l]),
    hg.le (le_trans (le_max_left _ _) (le_max_right _ _)),
    ((hg.mul hd).mul ((cost_X h.le 2).pow 2)).le (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  all_goals intro g hg';apply hB;simp only [l,mem_union];right
  · exact Or.inl (Or.inl (mem_image_of_mem _ (mem_range.mpr hg')))
  · exact Or.inl (Or.inr (mem_image_of_mem _ (mem_range.mpr hg')))
  · exact Or.inr (mem_image_of_mem _ (mem_range.mpr hg'))

section BoundHigh
variable {r B C : ℝ} {x : Grid}

def bounded (r C : ℝ) (x : Grid) := ∀ N a, cost r (x N a) (C^(N+a))

theorem choose_cap (hC : 1 ≤ C) (n i : ℕ) :
    (↑(n.choose i):ℝ) ≤ C^i*(1/C+1)^n := by
  have h : 0 < C := by linarith
  by_cases hi : i ≤ n
  · rw [add_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun j => (1/C)^j*1^(n-j)*(↑(n.choose j):ℝ))
      (fun j _ => by positivity) (mem_range.mpr (show i < n+1 by omega))) (by positivity))
    rw [one_pow,mul_one,←mul_assoc,←mul_pow,mul_one_div,div_self h.ne',one_pow,one_mul]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  positivity

theorem cost_comb (hb : Caps r B) (hC : 1 ≤ C) (N a : ℕ) :
    cost r (comb N a) (2*B*C^(a+1)*(1/C+1)^(N+1)) := by
  have h : 0 < C := by linarith
  have h' := (choose_cap hC (N+1) a).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hC (show a ≤ a+1 by omega)) (by positivity))
  refine ((hb.co.mul ((cost_nat hb.pos _).le (choose_cap hC (N+1) (a+1)))).sub
    (hb.sq.mul ((cost_nat hb.pos _).le h'))).le ?_
  exact le_of_eq (by ring)

theorem cap_wt (hb : Caps r B) (N g : ℕ) (hg : g < 5) :
    cost r (wtG N g) B := by
  unfold wtG
  split
  · exact hb.t g hg
  · exact (cost_zero hb.pos).le (by linarith [hb.big])

theorem cap_flux (hb : Caps r B) (hC : 1 ≤ C) (hx : bounded r C x) (N : ℕ) :
    cost r (flux x N) (5*B*C^(N+2)) := by
  convert cost_sum (range 5) (f:=fun g => wtG N g*x (deps N g) 0) hb.pos
    (B:=B*C^(N+2)) (fun g hg => (cap_wt hb N g (mem_range.mp hg)).mul
      ((hx _ _).le (pow_le_pow_right₀ hC (by unfold deps;have := mem_range.mp hg;omega)))) using 1
  all_goals norm_num [flux,mul_assoc]

theorem cap_back (h : 0 ≤ r) (hC : 1 ≤ C) (hx : bounded r C x) (N a : ℕ) :
    cost r (back x N a) (C^(N+a)) := by
  unfold Layers.back
  split
  · exact (cost_zero h).le (pow_nonneg (by linarith) _)
  · exact (hx _ _).le (pow_le_pow_right₀ hC (by omega))

theorem cap_mix (hb : Caps r B) (hC : 1 ≤ C) (hx : bounded r C x)
    (N a g : ℕ) (hg : g < 5) : cost r (mix x N a g) (3*B*C^(N+a+3)) := by
  have h (l : ℕ) (hl : l ≤ a+1) := pow_le_pow_right₀ hC
    (show deps N g+l ≤ N+a+3 by unfold deps;omega)
  exact (((hb.co.mul ((hx _ _).le (h (a+1) le_rfl))).add
    ((hb.l g hg).mul ((hx _ _).le (h a (by omega))))).add
    ((hb.s g hg).mul ((cap_back hb.pos hC hx _ _).le (h a (by omega))))).le
      (le_of_eq (by ring))

theorem cap_err (hb : Caps r B) (hC : 1 ≤ C) (hx : bounded r C x) (N a : ℕ) :
    cost r (err x N a) (27*B^2*C^(N+a+3)*(1/C+1)^(N+1)) := by
  have h : 0 < C := by linarith
  have hn : 0 ≤ B := by linarith [hb.big]
  have hv : 1 ≤ (1/C+1)^(N+1) := one_le_pow₀ (by simp [h.le])
  have hm := cost_sum (range 5) (f:=fun g => wtG N g*mix x N a g) hb.pos
    (fun g hg => (cap_wt hb N g (mem_range.mp hg)).mul (cap_mix hb hC hx N a g (mem_range.mp hg)))
  have hc := pow_le_pow_right₀ hC (show N+a ≤ N+a+3 by omega)
  refine ((((cost_comb hb hC N a).mul (cap_flux hb hC hx N)).sub hm).add
    (hb.prod.mul ((hb.co.mul ((hx _ _).le hc)).sub
      (hb.sq.mul ((cap_back hb.pos hC hx _ _).le hc))))).le ?_
  rw [card_range]
  have hx' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 17*B^2*C^(N+a+3) by positivity)
  norm_num at hx' ⊢
  simp only [pow_add] at hx' ⊢
  linarith only [hx']

def fits (r B C : ℝ) (N : ℕ) :=
  54*B^3*C^3*(1/C+1)*(r^2*(1/C+1))^N ≤ 1

theorem cap_damp (hb : Caps r B) (hC : 1 ≤ C) (hx : bounded r C x) (N a : ℕ)
    (hf : fits r B C N) : cost r (q0^N*err x N a) (C^(N+a)/(2*B)) := by
  have h : 0 < C := by linarith
  have hn : 0 < B := by linarith [hb.big]
  refine (((cost_X hb.pos 2).pow N).mul (cap_err hb hC hx N a)).le ?_
  rw [le_div_iff₀ (by positivity)]
  unfold fits at hf
  convert mul_le_mul_of_nonneg_right hf (pow_nonneg h.le (N+a)) using 1 <;>
    simp only [one_mul,mul_pow,pow_add] <;> ring

theorem get_fit (hb : Caps r B) (hr : r<1) :
    ∃ C : ℝ, 1 ≤ C ∧ 10*B ≤ C ∧ ∃ L : ℕ, 4 ≤ L ∧ ∀ N : ℕ, L ≤ N+2 → fits r B C N := by
  have ht : 0 < 1-r^2 := by nlinarith [hb.pos]
  let C := max (10*B) (1/(1-r^2))
  have hc : 10*B ≤ C := le_max_left _ _
  have hC : 1 ≤ C := by linarith [hb.big]
  have h : 0 < C := by linarith
  have h' : r^2*(1/C+1) < 1 := by
    have hd : 1 ≤ C*(1-r^2) := (div_le_iff₀ ht).mp (le_max_right _ _)
    rw [div_add_one h.ne',←mul_div_assoc,div_lt_iff₀ h]
    linarith
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h').const_mul
    (54*B^3*C^3*(1/C+1))
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (hl.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨C,hC,hc,n+4,by omega,fun N hN => (hn N (by omega)).le⟩

set_option maxHeartbeats 600000 in
theorem cap_high (hb : Caps r B) (hC : 1 ≤ C) (hc : 10*B ≤ C)
    (hx : bounded r C x) {L N : ℕ} (hl : 4 ≤ L) (hN : L ≤ N)
    (hf : ∀ j, L ≤ j+2 → fits r B C j) (a : ℕ) :
    cost r (high x N a) (C^(N+a)) := by
  have hp : 0 < C := by linarith
  have hn : 0 < B := by linarith [hb.big]
  have half (j : ℕ) (hj : 1 ≤ j) : 5*B*C^(j-1) ≤ C^j/2 := by
    have e : C^j=C*C^(j-1) := by rw [←pow_succ',Nat.sub_add_cancel hj]
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le (j-1))]
  unfold high
  split_ifs with ha
  · subst a
    have hs := cost_sum (range 4) (f:=fun g => step g*x (N-4+g) 0) hb.pos (B:=B*C^(N-1))
      (fun g hg => (hb.t g (by have := mem_range.mp hg;omega)).mul
        ((hx _ _).le (pow_le_pow_right₀ hC (by have := mem_range.mp hg;omega))))
    have h₁ := pow_le_pow_right₀ hC (show N-2+0 ≤ N-1 by omega)
    refine (((hb.e.mul ((hx (N-2) 0).le h₁)).sub hs).sub
      (cap_damp hb hC hx (N-2) 0 (hf (N-2) (by omega)))).le ?_
    have h₂ := div_le_div₀ (pow_nonneg hp.le N) (pow_le_pow_right₀ hC (show N-2 ≤ N by omega))
      (show (0:ℝ)<2 by norm_num) (show (2:ℝ) ≤ 2*B by linarith [hb.big])
    norm_num
    linarith only [half N (by omega),h₂]
  · refine ((hb.up.mul (hx N (a-1))).add
      (hb.gi.mul (cap_damp hb hC hx N a (hf N (by omega))))).le ?_
    rw [show N+(a-1)=N+a-1 by omega,show B*(C^(N+a)/(2*B))=C^(N+a)/2 by field_simp]
    linarith only [half (N+a) (by omega),show 0 ≤ B*C^(N+a-1) by positivity]
end BoundHigh

/- The transition on high levels. Its iterates stabilize coefficient by
   coefficient, giving an expansion in finitely many bounded columns. -/

theorem high_sub (x y : Grid) (N a : ℕ) :
    high (x-y) N a=high x N a-high y N a := by
  have hb (j i : ℕ) : back (x-y) j i=back x j i-back y j i := by
    unfold Layers.back;split <;> simp
  have hf (j : ℕ) : flux (x-y) j=flux x j-flux y j := by
    simp only [flux,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hm (j i g : ℕ) : mix (x-y) j i g=mix x j i g-mix y j i g := by
    simp only [mix,hb,Pi.sub_apply,mul_sub];abel
  have he (j i : ℕ) : err (x-y) j i=err x j i-err y j i := by
    simp only [err,hb,Pi.sub_apply,hf,hm,mul_sub,sum_sub_distrib];abel
  unfold high
  split <;> simp only [he,Pi.sub_apply,mul_sub,sum_sub_distrib] <;> abel

theorem high_mul (c : S) (x : Grid) (N a : ℕ) :
    high (fun j i => c*x j i) N a=c*high x N a := by
  have m (u v : S) : u*(c*v)=c*(u*v) := mul_left_comm _ _ _
  let y : Grid := fun j i => c*x j i
  have hb (j i : ℕ) : back y j i=c*back x j i := by
    unfold Layers.back;split <;> simp [y]
  have hf (j : ℕ) : flux y j=c*flux x j := by
    simp only [flux,y,m,mul_sum]
  have hm (j i g : ℕ) : mix y j i g=c*mix x j i g := by
    simp only [mix,hb,y,m,mul_add]
  have he (j i : ℕ) : err y j i=c*err x j i := by
    simp only [err,hf,hm,hb,y,m,mul_sub,mul_sum,mul_add]
  change high y N a=_
  unfold high
  split <;> simp only [he,y,m,mul_sub,mul_sum,mul_add]
theorem high_zero (N a : ℕ) : high 0 N a=0 := by
  have h := high_sub 0 0 N a
  simpa using h

theorem high_add (x y : Grid) (N a : ℕ) :
    high (x+y) N a=high x N a+high y N a := by
  have h := high_sub (x+y) y N a
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem high_sum (l : Finset ι) (x : ι → Grid) (N a : ℕ) :
    high (∑ i ∈ l,x i) N a=∑ i ∈ l,high (x i) N a := by
  induction l using Finset.induction_on with
  | empty => simp [high_zero]
  | insert i l hi ih => rw [sum_insert hi,sum_insert hi,high_add,ih]

theorem xq : (X:S) ∣ q0 := dvd_pow_self X (by decide : 2 ≠ 0)
theorem err_dvd (x : Grid) (d : S) (N a : ℕ)
    (h : ∀ i ≤ N+2, ∀ j, d ∣ x i j) : d ∣ err x N a := by
  have hb (i : ℕ) (hi : i ≤ N+2) : d ∣ back x i a := by
    unfold Layers.back;split
    · exact dvd_zero _
    · exact h i hi _
  have hf : d ∣ flux x N := by
    apply Finset.dvd_sum
    intro g hg
    exact dvd_mul_of_dvd_right (h _ (by unfold deps;have := mem_range.mp hg;omega) _) _
  unfold err
  refine dvd_add (dvd_sub (dvd_mul_of_dvd_right hf _) (Finset.dvd_sum ?_))
    (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right (h N (by omega) _) _)
      (dvd_mul_of_dvd_right (hb N (by omega)) _)) _)
  intro g hg
  have hd : deps N g ≤ N+2 := by unfold deps;have := mem_range.mp hg;omega
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_mul_of_dvd_right (h _ hd _) _)
    (dvd_mul_of_dvd_right (h _ hd _) _)) (dvd_mul_of_dvd_right (hb _ hd) _)) _

def closeAt (x : Grid) (t : ℕ) := ∀ k N : ℕ, 4*k+N ≤ t → ∀ a, (X:S)^k ∣ x N a
theorem close_high (x : Grid) (t : ℕ) (h : closeAt x t) (k N : ℕ)
    (hN : 4 ≤ N) (ht : 4*k+N ≤ t+1) (a : ℕ) : (X:S)^k ∣ high x N a := by
  cases k with
  | zero => simp
  | succ k =>
    have he (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ N) :
        (X:S)^(k+1) ∣ q0^i*err x i j := by
      rw [pow_succ']
      exact mul_dvd_mul (xq.trans (dvd_pow_self _ (by omega))) (err_dvd _ _ i j
        (fun m hm => h k m (by omega)))
    unfold high
    split
    · refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right (h _ _ (by omega) _) _)
        (Finset.dvd_sum ?_)) (he _ _ (by omega) (by omega))
      intro g hg
      exact dvd_mul_of_dvd_right (h _ _ (by have := mem_range.mp hg;omega) _) _
    · refine dvd_add ?_ (dvd_mul_of_dvd_right (he _ _ (by omega) (by omega)) _)
      rw [pow_succ']
      exact mul_dvd_mul (dvd_mul_of_dvd_right (xq.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
        (h _ _ (by omega) _)

def evolve (L : ℕ) (b x : Grid) : Grid := fun N a => if N < L then b N a else high x N a
def stage (L : ℕ) (b : Grid) : ℕ → Grid
  | 0 => 0
  | k+1 => evolve L b (stage L b k)

theorem close_begin (x : Grid) : closeAt x 0 := by
  intro k N he a
  rw [show k=0 by omega,pow_zero]
  exact one_dvd _
theorem close_next {L : ℕ} (hL : 4 ≤ L) (b x y : Grid) (t : ℕ) (h : closeAt (x-y) t) :
    closeAt (evolve L b x-evolve L b y) (t+1) := by
  intro k N ht a
  simp only [evolve,Pi.sub_apply]
  split
  · rw [sub_self];exact dvd_zero _
  · rw [←high_sub];exact close_high _ t h k N (by omega) ht a

theorem close_stages {L : ℕ} (hL : 4 ≤ L) (b : Grid) (i j : ℕ) (hi : i ≤ j) :
    closeAt (stage L b i-stage L b j) i := by
  induction i generalizing j with
  | zero => exact close_begin _
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact close_next hL b _ _ i (ih j (by omega))

def depth (k N : ℕ) := 4*(k+1)+N
def extend (L : ℕ) (b : Grid) : Grid :=
  fun N a => PowerSeries.mk fun k => coeff k (stage L b (depth k N) N a)

theorem close_value {i k N a : ℕ} {x y : Grid} (hx : closeAt (x-y) i)
    (hi : depth k N ≤ i) : coeff k (x N a)=coeff k (y N a) := by
  have e := X_pow_dvd_iff.mp (hx (k+1) N hi a) k (by omega)
  simpa only [Pi.sub_apply,map_sub,sub_eq_zero] using e
theorem extend_value {L : ℕ} (hL : 4 ≤ L) (b : Grid) (k N a i : ℕ)
    (hi : depth k N ≤ i) : coeff k (extend L b N a)=coeff k (stage L b i N a) := by
  rw [extend,coeff_mk]
  exact close_value (close_stages hL b _ _ hi) le_rfl

theorem close_extend {L : ℕ} (hL : 4 ≤ L) (b : Grid) (i : ℕ) :
    closeAt (extend L b-stage L b i) i := by
  intro k N ht a
  apply X_pow_dvd_iff.mpr
  intro j hj
  simp only [Pi.sub_apply,map_sub,sub_eq_zero]
  exact extend_value hL b j N a i (by unfold depth;omega)

theorem extend_evolves {L : ℕ} (hL : 4 ≤ L) (b : Grid) :
    evolve L b (extend L b)=extend L b := by
  funext N a
  ext k
  rw [extend_value hL b k N a (depth k N+1) (by omega)]
  exact close_value (close_next hL b _ _ _ (close_extend hL b (depth k N))) (by omega)

theorem evolve_unique {L : ℕ} (hL : 4 ≤ L) (b x y : Grid)
    (hx : evolve L b x=x) (hy : evolve L b y=y) : x=y := by
  have h (i : ℕ) : closeAt (x-y) i := by
    induction i with
    | zero => exact close_begin _
    | succ i ih => simpa only [hx,hy] using close_next hL b _ _ _ ih
  funext N a
  ext k
  exact close_value (h (depth k N)) le_rfl

theorem extend_bound {r B C : ℝ} (hb : Caps r B) (hC : 1 ≤ C) (hc : 10*B ≤ C)
    {L : ℕ} (hl : 4 ≤ L) (hf : ∀ j, L ≤ j+2 → fits r B C j)
    {b : Grid} (h : bounded r C b) : bounded r C (extend L b) := by
  have hs (i : ℕ) : bounded r C (stage L b i) := by
    induction i with
    | zero =>
      intro N a
      exact (cost_zero hb.pos).le (pow_nonneg (by linarith) _)
    | succ i ih =>
      intro N a
      rw [stage,evolve]
      split_ifs with hn
      · exact h N a
      · exact cap_high hb hC hc ih hl (by omega : L ≤ N) hf a
  intro N a
  refine ⟨hb.pos,fun n => ?_⟩
  apply le_trans _ ((hs (depth n N) N a).2 n)
  apply le_of_eq
  refine sum_congr rfl (fun j hj => ?_)
  unfold amount
  rw [extend_value hl b j N a (depth n N) (by unfold depth;have := mem_range.mp hj;omega)]

abbrev Cell (L : ℕ) := Fin L × Fin L
def seed {L : ℕ} (i : Cell L) : Grid := fun N a =>
  if i.1.val=N ∧ i.2.val=a then 1 else 0
def basisY {L : ℕ} (i : Cell L) : S := Y i.1.val i.2.val
theorem seed_decomp (L N a : ℕ) (hn : N < L) :
    Y N a=∑ i : Cell L,basisY i*seed i N a := by
  by_cases ha : a < L
  · symm
    rw [sum_eq_single (⟨N,hn⟩,⟨a,ha⟩)]
    · simp [basisY,seed]
    · intro i _ hi
      have hf : ¬ (i.1.val=N ∧ i.2.val=a) := by
        intro h
        exact hi (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      simp [seed,hf]
    · simp
  · rw [Y_last N a (by omega)]
    symm
    apply sum_eq_zero
    intro i _
    simp [seed,show i.2.val ≠ a by omega]

theorem extend_decomp {L : ℕ} (hl : 4 ≤ L) (N a : ℕ) :
    Y N a=∑ i : Cell L,basisY i*extend L (seed i) N a := by
  let v (i : Cell L) : Grid := fun j k => basisY i*extend L (seed i) j k
  have e : Y=∑ i : Cell L,v i := by
    apply evolve_unique hl Y
    · funext j k
      rw [evolve]
      split
      · rfl
      · exact (Y_high (by omega) _).symm
    funext j k
    have et (i : Cell L) :
        (if j<L then seed i j k else high (extend L (seed i)) j k)=extend L (seed i) j k :=
      congrFun (congrFun (extend_evolves hl (seed i)) j) k
    rw [evolve,Finset.sum_apply,Finset.sum_apply]
    split_ifs with hj
    · rw [seed_decomp L j k hj]
      refine sum_congr rfl (fun i _ => ?_)
      simpa only [if_pos hj,v] using congrArg (basisY i * ·) (et i)
    · rw [high_sum]
      refine sum_congr rfl (fun i _ => ?_)
      unfold v
      rw [high_mul]
      simpa only [if_neg hj] using congrArg (basisY i * ·) (et i)
  simpa only [v,Finset.sum_apply] using congrFun (congrFun e N) a

theorem decomp {r : ℝ} (hr : 0 < r) (hr' : r<1) :
    ∃ (L : ℕ) (C : ℝ) (v : Cell L → Grid), 1 ≤ C ∧ (∀ i, bounded r C (v i)) ∧
      ∀ N a, Y N a=∑ i : Cell L,basisY i*v i N a := by
  obtain ⟨B,hb⟩ := get_caps r hr hr'
  obtain ⟨C,hC,hc,L,hL,hf⟩ := get_fit hb hr'
  refine ⟨L,C,fun i => extend L (seed i),hC,fun i =>
    extend_bound hb hC hc hL hf ?_,extend_decomp hL⟩
  intro N a
  unfold seed
  split
  · exact (cost_one hr.le).le (one_le_pow₀ hC)
  · exact (cost_zero hr.le).le (pow_nonneg (by linarith) _)

/- The small characteristic root and the quadratic extension on each disk. -/

def theta := (0-1:S)+2*q0+2*q0^2-q0^3
theorem ptheta : poly theta :=
  (((poly_zero.sub poly_one).add (p2.mul pq)).add (p2.mul (pq.pow 2))).sub (pq.pow 3)
def slant (z : S) := -1+(theta+1)*z-q0^3*z^2

theorem slant_step (n : ℕ) {x y : S} (h : X^n ∣ x-y) : X^(n+1) ∣ slant x-slant y := by
  have hb : (X:S) ∣ theta+1 := by rw [X_dvd_iff];simp [theta,q0,T]
  rw [pow_succ,show slant x-slant y=(x-y)*(theta+1-q0^3*(x+y)) by unfold slant;ring]
  exact mul_dvd_mul h (dvd_sub hb (dvd_mul_of_dvd_left (xq.trans (dvd_pow_self _ (by decide))) _))

theorem root_exists : ∃ z : S, 1-theta*z+q0^3*z^2=0 := by
  let v (n : ℕ) := slant^[n] (0:S)
  have e (n : ℕ) : v (n+1)=slant (v n) := Function.iterate_succ_apply' _ _ _
  have h (n j : ℕ) (hn : n ≤ j) : X^n ∣ v n-v j := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      cases j with
      | zero => omega
      | succ j => rw [e,e];exact slant_step _ (ih _ (by omega))
  let z : S := PowerSeries.mk fun k => coeff k (v (k+1))
  have hi (n : ℕ) : X^n ∣ z-v n := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub,show coeff k z=coeff k (v (k+1)) by simp [z],←map_sub]
    exact X_pow_dvd_iff.mp (h (k+1) n hk) k (by omega)
  have he : z=slant z := by
    apply by_powers
    intro n
    have hv := slant_step n (hi n)
    rw [←e] at hv
    exact (pow_dvd_pow X (show n ≤ n+1 by omega)).trans
      (by simpa using dvd_sub (hi (n+1)) hv)
  refine ⟨z,?_⟩
  unfold slant at he
  linear_combination he

def alpha : S := root_exists.choose
theorem alpha_eq : 1-theta*alpha+q0^3*alpha^2=0 := root_exists.choose_spec
theorem alpha_const : constantCoeff alpha = -1 := by
  have h := congrArg constantCoeff alpha_eq
  simp [theta,q0,T] at h
  linarith
def disc := theta-2*q0^3*alpha
theorem disc_sq : poly (disc^2) := by
  rw [show disc^2=theta^2-4*q0^3 by unfold disc;linear_combination 4*q0^3*alpha_eq]
  exact (ptheta.pow _).sub (p4.mul (pq.pow _))
theorem disc_ne : disc≠0 := by
  intro h
  simpa [disc,theta,q0,T] using congrArg constantCoeff h

abbrev FieldS := FractionRing S
def emb : S →+* FieldS := algebraMap S FieldS
theorem emb_inj : Function.Injective emb := IsFractionRing.injective _ _
theorem emb_ne {x : S} (h : x≠0) : emb x≠0 := by
  intro e;exact h (emb_inj (e.trans (map_zero emb).symm))

section Algebra
variable {s : ℝ} {a b c x y : S}

def inside (s : ℝ) (x : S) := ∃ a b : S, slow s a ∧ slow s b ∧ x=a+b*disc
theorem ins (ha : slow s a) : inside s a := ⟨a,0,ha,poly_slow poly_zero,by ring⟩
theorem ins_one : inside s 1 := ins (poly_slow poly_one)
theorem ins_zero : inside s 0 := ins (poly_slow poly_zero)
theorem ins_disc : inside s disc :=
  ⟨0,1,poly_slow poly_zero,poly_slow poly_one,by ring⟩
theorem inside.mul (ha : inside s a) (hb : inside s b) : inside s (a*b) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  obtain ⟨m,n,hm,hn,rfl⟩ := hb
  exact ⟨u*m+v*n*disc^2,u*n+v*m,(hu.mul hm).add ((hv.mul hn).mul (poly_slow disc_sq)),
    (hu.mul hn).add (hv.mul hm),by ring⟩
theorem inside.add (ha : inside s a) (hb : inside s b) : inside s (a+b) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  obtain ⟨m,n,hm,hn,rfl⟩ := hb
  exact ⟨u+m,v+n,hu.add hm,hv.add hn,by ring⟩
theorem inside.neg (ha : inside s a) : inside s (-a) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  exact ⟨0-u,0-v,(poly_slow poly_zero).sub hu,(poly_slow poly_zero).sub hv,by ring⟩

def contained (s : ℝ) (f : FieldS) := ∃ a b : S, b≠0 ∧ inside s a ∧ inside s b ∧ emb b*f=emb a
theorem inside.mem (ha : inside s a) : contained s (emb a) :=
  ⟨a,1,one_ne_zero,ha,ins_one,by rw [map_one,one_mul]⟩
theorem cm_zero : contained s 0 := by rw [←map_zero emb];exact ins_zero.mem
def subK (s : ℝ) : Subfield FieldS where
  carrier := {x | contained s x}
  zero_mem' := cm_zero
  one_mem' := by change contained s 1;rw [←map_one emb];exact ins_one.mem
  add_mem' := by
    rintro x y ⟨a,b,hb,ha,hb',ex⟩ ⟨u,v,hv,hu,hv',ey⟩
    refine ⟨a*v+b*u,b*v,mul_ne_zero hb hv,(ha.mul hv').add (hb'.mul hu),hb'.mul hv',?_⟩
    simp only [map_mul,map_add,←ex,←ey]
    ring
  neg_mem' := by
    rintro x ⟨a,b,hb,ha,hb',ex⟩
    exact ⟨-a,b,hb,ha.neg,hb',by rw [map_neg,←ex,mul_neg]⟩
  mul_mem' := by
    rintro x y ⟨a,b,hb,ha,hb',ex⟩ ⟨u,v,hv,hu,hv',ey⟩
    refine ⟨a*u,b*v,mul_ne_zero hb hv,ha.mul hu,hb'.mul hv',?_⟩
    simp only [map_mul,←ex,←ey]
    ring
  inv_mem' := by
    rintro x ⟨a,b,hb,ha,hb',ex⟩
    by_cases h : x=0
    · rw [h,inv_zero];exact cm_zero
    have hx : a≠0 := by intro he;exact mul_ne_zero (emb_ne hb) h (by rw [ex,he,map_zero])
    exact ⟨b,a,hx,hb',ha,by rw [←ex,mul_inv_cancel_right₀ h]⟩

def base (s : ℝ) (x : S) := emb x ∈ subK s
theorem base_slow (h : slow s x) : base s x := (ins h).mem
theorem base_poly (h : poly x) : base s x := base_slow (poly_slow h)
theorem base.add (hx : base s x) (hy : base s y) : base s (x+y) := by
  rw [base,map_add];exact (subK s).add_mem hx hy
theorem base.sub (hx : base s x) (hy : base s y) : base s (x-y) := by
  rw [base,map_sub];exact (subK s).sub_mem hx hy
theorem base.mul (hx : base s x) (hy : base s y) : base s (x*y) := by
  rw [base,map_mul];exact (subK s).mul_mem hx hy
theorem base.pow (hx : base s x) (n : ℕ) : base s (x^n) := by
  rw [base,map_pow];exact (subK s).pow_mem hx n
theorem base.cancel (hx : base s x) (hne : x≠0) (h : base s (x*y)) : base s y := by
  rw [base,map_mul] at h
  rw [base,←mul_div_cancel_left₀ (emb y) (emb_ne hne)]
  exact (subK s).div_mem h hx
theorem base_one : base s 1 := base_poly poly_one
theorem base_q : base s q0 := base_poly pq
theorem q_ne : q0≠0 := pow_ne_zero 2 X_ne_zero
theorem base_alpha : base s alpha := by
  have h : (2:S)≠0 := by intro e;rw [←one_add_one_eq_two] at e;have h := congrArg constantCoeff e;rw [map_add,map_one,map_zero] at h;omega
  apply ((base_poly p2).mul (base_q.pow 3)).cancel (mul_ne_zero h (pow_ne_zero _ q_ne))
  rw [show 2*q0^3*alpha=theta-disc by unfold disc;ring]
  exact (base_poly ptheta).sub ins_disc.mem

theorem slow_nice (h : slow s x) : nice s (toQ x) :=
  ⟨x,1,one_ne_zero,poly_slow poly_one,h,by simp⟩
theorem inside.span (h : inside s x) : locSpan s (toQ disc) (toQ x) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨toQ u,toQ v,slow_nice hu,slow_nice hv,by rw [map_add,map_mul]⟩
theorem base.loc (h : base s x) : locAlong s (toQ disc) (toQ x) := by
  obtain ⟨a,b,hb,ha,hb',e⟩ := show contained s (emb x) from h
  rw [←map_mul] at e
  refine locAlong.form ?_ (Q_ne hb) hb'.span ?_
  · rw [←map_pow];exact slow_nice (poly_slow disc_sq)
  · rw [←map_mul,emb_inj e];exact ha.span
end Algebra

/- Separate by a linear projection and clear the finitely many denominators. -/

structure Probe (s : ℝ) where
  op : S →+ FieldS
  killed : ∀ x, base s x → op x=0
  detect : ∀ x, op x=0 → base s x
  lin : ∀ a, base s a → ∀ x, op (a*x)=emb a*op x

section Dual
variable {s : ℝ} {P : Probe s} {u u' v v' a : S}

theorem retraction (K : Subfield FieldS) :
    ∃ g : FieldS →ₗ[K] K, ∀ w : K, g (w:FieldS)=w := by
  obtain ⟨g,hg⟩ := (Algebra.linearMap K FieldS).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective (fun w : K => (w:FieldS)) from Subtype.val_injective))
  exact ⟨g,fun w => DFunLike.congr_fun hg w⟩

theorem get_probe (s : ℝ) [Fintype ι] (y : ι → S) :
    ∃ (P : Probe s) (u : ι → S), ∀ i, P.op (y i)=emb (u i) := by
  let K := subK s
  obtain ⟨g,hg⟩ := retraction K
  let f : S →+ FieldS := emb.toAddMonoidHom - K.subtype.toAddMonoidHom.comp
    (g.toAddMonoidHom.comp emb.toAddMonoidHom)
  have ef (x : S) : f x=emb x-(g (emb x):FieldS) := rfl
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S)
    univ (fun i => f (y i))
  have eb : emb b.val≠0 := emb_ne (nonZeroDivisors.coe_ne_zero b)
  let p : S →+ FieldS := (AddMonoidHom.mulLeft (emb b.val)).comp f
  have ep (x : S) : p x=emb b.val*f x := rfl
  have h₁ (x : S) (h : base s x) : p x=0 := by
    rw [ep,ef,hg (⟨emb x,h⟩:K),sub_self,mul_zero]
  have h₂ (x : S) (h : p x=0) : base s x := by
    rw [ep,ef,mul_eq_zero,or_iff_right eb,sub_eq_zero] at h
    rw [base,h]
    exact (g (emb x)).property
  have h₃ (a : S) (ha : base s a) (x : S) : p (a*x)=emb a*p x := by
    have em : (g (emb a*emb x):FieldS)=emb a*(g (emb x):FieldS) :=
      congrArg (fun w : K => (w:FieldS)) (g.map_smul (⟨emb a,ha⟩:K) (emb x))
    rw [ep,ep,ef,ef,map_mul,em]
    ring
  have hd (i : ι) : ∃ z : S, p (y i)=emb z := by
    obtain ⟨z,hz⟩ := hb i (mem_univ i)
    refine ⟨z,?_⟩
    rw [Algebra.smul_def] at hz
    exact hz.symm
  choose v hv using hd
  exact ⟨⟨p,h₁,h₂,h₃⟩,v,hv⟩

def links (P : Probe s) (u u' : S) := P.op u=emb u'
theorem links.add (h : links P u u') (k : links P v v') : links P (u+v) (u'+v') := by
  rw [links,map_add,map_add,h,k]
theorem links.sub (h : links P u u') (k : links P v v') : links P (u-v) (u'-v') := by
  rw [links,map_sub,map_sub,h,k]
theorem links.mul (h : links P u u') (ha : base s a) : links P (a*u) (a*u') := by
  rw [links,P.lin _ ha,map_mul,h]
theorem links.right (h : links P u u') (ha : base s a) : links P (u*a) (u'*a) := by
  rw [mul_comm u,mul_comm u'];exact h.mul ha
theorem links.cancel (ha : base s a) (hn : a≠0)
    (h : links P (a*u) (a*u')) : links P u u' := by
  rw [links,P.lin _ ha,map_mul] at h
  exact mul_left_cancel₀ (emb_ne hn) h
theorem links.cancel_add (h : links P (u+v) (u'+v')) (k : links P v v') :
    links P u u' := by simpa using h.sub k
theorem links.cancel_sub (h : links P (u-v) (u'-v')) (k : links P v v') :
    links P u u' := by simpa using h.add k
theorem links.eq (h : links P u u') (k : links P u v') : u'=v' :=
  emb_inj (Eq.trans (Eq.symm h) k)
theorem links.base (P : Probe s) (ha : base s a) : links P a 0 :=
  (P.killed _ ha).trans (map_zero _).symm
theorem link0 : links P 0 0 := (map_zero _).trans (map_zero _).symm
theorem link_sum (l : Finset ι) {x y : ι → S} (h : ∀ i ∈ l, links P (x i) (y i)) :
    links P (∑ i ∈ l,x i) (∑ i ∈ l,y i) := by
  rw [links,map_sum,map_sum]
  exact sum_congr rfl h
end Dual

/- Polynomial weights described by finite differences. -/

abbrev Row := ℕ → S
def deltaW (w : Row) : Row := fun i => w (i+1)-w i
def height : ℕ → Row → Prop
  | 0, w => ∀ i, w i=0
  | k+1, w => poly (w 0) ∧ height k (deltaW w)
def mark (w : Row) := ∃ k, height k w

section Marks
variable {w v : Row} {j k : ℕ}

theorem height.val (h : height k w) (i : ℕ) : poly (w i) := by
  induction k generalizing w i with
  | zero => rw [show w i=0 from h i];exact poly_zero
  | succ k ih =>
    rw [height] at h
    induction i with
    | zero => exact h.1
    | succ i hi =>
      simpa [deltaW] using (ih h.2 i).add hi
theorem height.zero (k : ℕ) : height k 0 := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => rw [height,show deltaW 0=0 by ext u;simp [deltaW]];exact ⟨poly_zero,ih⟩
theorem height.shift (h : height k w) (a : ℕ) : height k (fun i => w (i+a)) := by
  induction k generalizing w with
  | zero => exact fun _ => h _
  | succ k ih =>
    refine ⟨h.val _,?_⟩
    have e := ih (w:=deltaW w) h.2
    change height k (deltaW _)
    unfold deltaW
    simpa only [deltaW,show ∀ i, i+a+1=i+1+a from fun _ => by omega] using e
theorem height.add (h : height k w) (h' : height k v) :
    height k (fun i => w i+v i) := by
  induction k generalizing w v with
  | zero => intro i;dsimp only;rw [h i,h' i,zero_add]
  | succ k ih =>
    refine ⟨(h.val _).add (h'.val _),?_⟩
    rw [show deltaW (fun i => w i+v i)=(fun i => deltaW w i+deltaW v i) by
      funext i;unfold deltaW;ring]
    exact ih h.2 h'.2

theorem height.mul (h : height j w) (h' : height k v) :
    height (j+k) (fun i => w i*v i) := by
  induction j generalizing w k v with
  | zero =>
    rw [show (fun i => w i*v i)=(0:Row) by funext i;rw [h i,zero_mul];rfl]
    exact height.zero _
  | succ j ih =>
    induction k generalizing v with
    | zero =>
      rw [show (fun i => w i*v i)=(0:Row) by funext i;rw [h' i,mul_zero];rfl]
      exact height.zero _
    | succ k hk =>
      rw [Nat.add_succ]
      refine ⟨(h.val _).mul (h'.val _),?_⟩
      rw [show deltaW (fun i => w i*v i)=(fun i => deltaW w i*v (i+1)+w i*deltaW v i) by
        funext i;unfold deltaW;ring]
      have he := ih h.2 (h'.shift 1)
      rw [show j+(k+1)=j+1+k by omega] at he
      exact he.add (hk h'.2)

theorem mark_binom (j a : ℕ) : mark (fun n => (((n+j).choose a):S)) := by
  induction a with
  | zero =>
    simp only [Nat.choose_zero_right,Nat.cast_one]
    exact ⟨1,poly_one,fun _ => sub_self _⟩
  | succ a ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+1,poly_nat _,?_⟩
    have e : deltaW (fun n => (((n+j).choose (a+1)):S))=(fun n => (((n+j).choose a):S)) := by
      funext i
      rw [deltaW,show i+1+j=i+j+1 by omega,Nat.choose,Nat.cast_add,add_sub_cancel_right]
    rw [e];exact h

theorem mark.mul (h : mark w) (h' : mark v) : mark (fun i => w i*v i) := by
  obtain ⟨j,h⟩ := h
  obtain ⟨k,h'⟩ := h'
  exact ⟨_,h.mul h'⟩

theorem cost_height {r : ℝ} (hr : 0 ≤ r) (hr' : r<1) (h : height k w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, cost r (w n) (B*2^n) := by
  induction k generalizing w with
  | zero =>
    exact ⟨0,le_rfl,fun i => by rw [h i,zero_mul];exact cost_zero hr⟩
  | succ k ih =>
    obtain ⟨B,hB,hb⟩ := ih (w:=deltaW w) h.2
    obtain ⟨A,ha⟩ := cost_some hr hr' (poly_slow (h.val 0))
    refine ⟨max A B,hB.trans (le_max_right _ _),fun n => ?_⟩
    induction n with
    | zero => rw [pow_zero,mul_one];exact ha.le (le_max_left _ _)
    | succ n hn =>
      have hs := ((hb n).le (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))).add hn
      rw [deltaW,sub_add_cancel] at hs
      exact hs.le (le_of_eq (by ring))
theorem mark_one : mark 1 := ⟨1,poly_one,fun _ => sub_self _⟩
end Marks
def measure (z : S) (w x : Row) : S := ∑' n, z^n*w n*x n

def fast (x : Row) := ∀ n : ℕ, (X:S)^n ∣ x n
theorem fast.sum {x : Row} (h : fast x) : Summable x := by
  apply sum_ord
  intro n
  exact (range (n+1)).finite_toSet.subset (fun i hi => mem_range.mpr (by
    by_contra! hn
    exact hi ((pow_dvd_pow _ hn).trans (h i))))
theorem fast_measure {z : S} (hz : X∣z) (w x : Row) :
    fast fun n => z^n*w n*x n :=
  fun n => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hz n) _) _

theorem cost_all {r : ℝ} {x : Row} {u : ℕ → ℝ} (hr : 0 ≤ r)
    (h : ∀ n, cost r (x n) (u n)) (l : Finset ℕ) :
    cost r (∑ i ∈ l,x i) (∑ i ∈ l,u i) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact cost_zero hr
  | insert i l hi ih => rw [sum_insert hi,sum_insert hi];exact (h i).add ih

theorem cost_inf {r : ℝ} {x : Row} {u : ℕ → ℝ} (hr : 0 ≤ r)
    (h : ∀ n, cost r (x n) (u n)) (hu : Summable u) (hf : fast x) :
    cost r (∑' i,x i) (∑' i,u i) := by
  refine ⟨hr,fun j => ?_⟩
  rw [←hf.sum.sum_add_tsum_nat_add j]
  have hd : (X:S)^j ∣ ∑' n, x (n+j) :=
    dvd_sumInf j (fun n => (pow_dvd_pow _ (by omega : j ≤ n+j)).trans (hf _))
  refine le_trans (le_trans ?_ ((cost_all hr h (range j)).2 j))
    (hu.sum_le_tsum _ (fun n _ => (h n).nn))
  apply sum_le_sum
  intro i hi
  rw [amount,map_add,X_pow_dvd_iff.mp hd i (mem_range.mp hi),add_zero]
  exact le_rfl

theorem small_power {r : ℝ} (hr : 0 ≤ r) (hr' : r<1) {p c : S}
    (hc : poly c) (he : p^2=c*p-q0^3) :
    ∃ (D : ℝ) (u v : Row), 1 ≤ D ∧ ∀ n,
      cost r (u n) (D^n) ∧ cost r (v n) (D^n) ∧ p^n=u n+v n*p := by
  obtain ⟨A,ha⟩ := cost_some hr hr' (poly_slow hc)
  obtain ⟨B,hb⟩ := cost_some hr hr' (poly_slow (pq.pow 3))
  let D := max (1+A) B
  have hD : 1 ≤ D := (le_add_of_nonneg_right ha.nn).trans (le_max_left _ _)
  have hd : 0 ≤ D := by linarith
  have h (n : ℕ) : ∃ u v : S, cost r u (D^n) ∧ cost r v (D^n) ∧ p^n=u+v*p := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero]
      exact ⟨1,0,cost_one hr,(cost_zero hr).le zero_le_one,by ring⟩
    | succ n ih =>
      obtain ⟨u,v,hu,hv,e⟩ := ih
      refine ⟨-(v*q0^3),u+v*c,?_,?_,?_⟩
      · rw [pow_succ];exact (hv.mul (hb.le (le_max_right _ _))).neg
      · apply (hu.add (hv.mul ha)).le
        rw [pow_succ,←mul_one_add]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hd _)
      · rw [pow_succ,e]
        linear_combination v*he
  choose u v h using h
  exact ⟨D,u,v,hD,h⟩

theorem slow_measure {r C D : ℝ} {m : ℕ} {w u : Row} {x : Grid} (hr : 0 ≤ r) (hr' : r<1)
    (hw : mark w) (hx : bounded r C x) (hu : ∀ n, cost r (u n) (D^n))
    (hm : m≠0) (hC : 1 ≤ C) (hD : 1 ≤ D) (hc : (r^2)^m*2*D*C<1)
    (a : ℕ) : slow r (measure (q0^m) w (fun n => u n*x n a)) := by
  obtain ⟨k,hk⟩ := hw
  obtain ⟨B,hB,hb⟩ := cost_height hr hr' hk
  have hp : 0 ≤ D := by linarith
  have hp' : 0 ≤ C := by linarith
  have hs := (summable_geometric_of_lt_one (by positivity) hc).mul_left (B*C^a)
  refine (cost_inf hr (u:=fun n => (B*C^a)*((r^2)^m*2*D*C)^n) (fun i => ?_) hs
    (fast_measure (xq.trans (dvd_pow_self _ hm)) _ _)).slow
  exact (((((cost_X hr 2).pow m).pow i).mul (hb i)).mul ((hu i).mul (hx i a))).le
    (le_of_eq (by simp only [mul_pow,pow_add];ring))

theorem base_measure {r C D : ℝ} {m : ℕ} {w u v : Row} {x : Grid} {p : S}
    (hr : 0 ≤ r) (hr' : r<1) (hw : mark w) (hx : bounded r C x)
    (hp : base r p) (hu : ∀ n, cost r (u n) (D^n) ∧ cost r (v n) (D^n) ∧ p^n=u n+v n*p)
    (hm : m≠0) (hC : 1 ≤ C) (hD : 1 ≤ D) (hc : (r^2)^m*2*D*C<1)
    (a : ℕ) : base r (measure (q0^m*p) w (fun n => x n a)) := by
  have h (u : Row) (hu : ∀ n, cost r (u n) (D^n)) :=
    base_slow (slow_measure hr hr' hw hx hu hm hC hD hc a)
  have e : measure (q0^m*p) w (fun n => x n a)=
      measure (q0^m) w (fun n => u n*x n a)+p*measure (q0^m) w (fun n => v n*x n a) := by
    have hf (t : Row) := (fast_measure (xq.trans (dvd_pow_self q0 hm)) w
      (fun n => t n*x n a)).sum
    rw [measure,measure,measure,mul_ts _ (hf v),←(hf u).tsum_add ((hf v).mul_left p)]
    refine tsum_congr (fun n => ?_)
    rw [mul_pow,(hu n).2.2]
    ring
  rw [e]
  exact (h u (fun i => (hu i).1)).add (hp.mul (h v (fun i => (hu i).2.1)))

def Root (z : S) := ∃ c : S, poly c ∧ 1-c*z+q0^3*z^2=0
theorem root_one : Root 1 := ⟨1+q0^3,poly_one.add (pq.pow _),by ring⟩
theorem root_alpha : Root alpha := ⟨theta,ptheta,alpha_eq⟩
theorem Root.ne {z : S} (h : Root z) : z≠0 := by
  rintro rfl
  obtain ⟨c,_,e⟩ := h
  simp at e
theorem batch_measure {r C : ℝ} {z : S} (hr : 0 < r) (hr' : r<1)
    (hz : base r z) (ht : Root z) (hC : 1 ≤ C) :
    ∃ m : ℕ, 0 < m ∧ ∀ (x : Grid), bounded r C x → ∀ (w : Row), mark w →
      ∀ a, base r (measure (q0^m*z) w (fun n => x n a)) := by
  obtain ⟨c,hc,e⟩ := ht
  have hp : (q0^3*z)^2=c*(q0^3*z)-q0^3 := by linear_combination q0^3*e
  obtain ⟨D,u,v,hD,h⟩ := small_power hr.le hr' hc hp
  have hs := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ r^2 by positivity) (by nlinarith)).mul_const 2).mul_const D).mul_const C
  rw [zero_mul,zero_mul,zero_mul] at hs
  obtain ⟨m,hm,hc⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    (hs.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨m+3,by omega,fun x hx w hw a => ?_⟩
  rw [pow_add,mul_assoc]
  exact base_measure hr.le hr' hw hx ((base_q.pow _).mul hz) h hm.ne' hC hD hc a

/- Transport marked evaluation identities from sufficiently small arguments
   back to the two characteristic roots. -/

def passes {s : ℝ} (P : Probe s) (z : S) (x y : Row) :=
  ∀ w, mark w → links P (measure z w x) (measure z w y)
def allPass {s : ℝ} (P : Probe s) (z : S) (x : Grid) :=
  ∀ a, passes P z (fun i => Y i a) (fun i => x i a)

theorem measure_sum {z : S} (hz : X ∣ z) (w : Row) (l : Finset ι) (x : ι → Row) :
    measure z w (fun n => ∑ i ∈ l,x i n)=∑ i ∈ l,measure z w (x i) := by
  simp only [measure,mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => (fast_measure hz w (x i)).sum)
theorem measure_mul {z : S} (hz : X ∣ z) (w x : Row) (b : S) :
    measure z w (fun n => b*x n)=b*measure z w x := by
  rw [measure,measure,mul_ts _ (fast_measure hz w x).sum]
  exact tsum_congr fun n => by ring
theorem measure_mul_mark (z : S) (w x t : Row) :
    measure z w (fun n => t n*x n)=measure z (fun n => w n*t n) x :=
  tsum_congr fun n => by ring
theorem measure_add {z : S} (hz : X ∣ z) (w x y : Row) :
    measure z w (fun n => x n+y n)=measure z w x+measure z w y := by
  simp only [measure,mul_add]
  exact (fast_measure hz w x).sum.tsum_add (fast_measure hz w y).sum
theorem measure_sub {z : S} (hz : X ∣ z) (w x y : Row) :
    measure z w (fun n => x n-y n)=measure z w x-measure z w y := by
  simp only [measure,mul_sub]
  exact (fast_measure hz w x).sum.tsum_sub (fast_measure hz w y).sum
theorem measure_q {z : S} (hz : X ∣ z) (w x : Row) :
    measure z w (fun n => q0^(n+2)*x n)=q0^2*measure (q0*z) w x := by
  rw [measure,measure,mul_ts _ (fast_measure (dvd_mul_of_dvd_right hz q0) w x).sum]
  exact tsum_congr fun n => by rw [mul_pow,pow_add];ring

section Transport
variable {s : ℝ} {P : Probe s} {z : S} {x y x' y' : Row} {b : S}
theorem passes.add (h : passes P z x y) (k : passes P z x' y') (hz : X ∣ z) :
    passes P z (fun n => x n+x' n) (fun n => y n+y' n) := by
  intro w hw
  rw [measure_add hz,measure_add hz];exact (h _ hw).add (k _ hw)
theorem passes.sub (h : passes P z x y) (k : passes P z x' y') (hz : X ∣ z) :
    passes P z (fun n => x n-x' n) (fun n => y n-y' n) := by
  intro w hw
  rw [measure_sub hz,measure_sub hz];exact (h _ hw).sub (k _ hw)
theorem passes.mul (h : passes P z x y) (hz : X ∣ z) (hb : base s b) :
    passes P z (fun n => b*x n) (fun n => b*y n) := by
  intro w hw
  rw [measure_mul hz,measure_mul hz];exact (h _ hw).mul hb
theorem passes.weight (h : passes P z x y) {t : Row} (ht : mark t) :
    passes P z (fun n => t n*x n) (fun n => t n*y n) := by
  intro w hw
  rw [measure_mul_mark,measure_mul_mark];exact h _ (hw.mul ht)
theorem passes.zero : passes P z 0 0 := by
  intro w _
  rw [show measure z w 0=0 by simp [measure]];exact link0
theorem pass_sum {f g : ι → Row} (hz : X ∣ z) (l : Finset ι)
    (h : ∀ i ∈ l, passes P z (f i) (g i)) :
    passes P z (fun n => ∑ i ∈ l,f i n) (fun n => ∑ i ∈ l,g i n) := by
  intro w hw
  rw [measure_sum hz,measure_sum hz]
  exact link_sum l (fun i hi => h i hi _ hw)
end Transport

def stem {s : ℝ} (P : Probe s) (x : Grid) := ∀ i a, links P (Y i a) (x i a)
def starts {s : ℝ} (P : Probe s) (x : Grid) :=
  ∀ z, base s z → Root z → ∃ m : ℕ, 0 < m ∧ allPass P (q0^m*z) x

theorem measure_vec {z : S} (hz : X∣z) [Fintype ι] (w : Row) (u : ι → S)
    (v : ι → Grid) (a : ℕ) :
    measure z w (fun n => ∑ i, u i*v i n a)=∑ i, u i*measure z w (fun n => v i n a) := by
  rw [measure_sum hz w univ (fun i n => u i*v i n a)]
  exact sum_congr rfl (fun i _ => measure_mul hz w (fun n => v i n a) (u i))

theorem probe_exists {s : ℝ} (hs : 0 < s) (hs' : s<1) :
    ∃ (P : Probe s) (x : Grid), stem P x ∧ starts P x := by
  obtain ⟨L,C,v,hC,hv,he⟩ := decomp hs hs'
  obtain ⟨P,u,hu⟩ := get_probe s (basisY (L:=L))
  have hl (i : Cell L) : links P (basisY i) (u i) := hu i
  let x : Grid := fun n a => ∑ i, u i*v i n a
  refine ⟨P,x,?_,?_⟩
  · intro n a
    rw [he n a]
    exact link_sum univ (fun i _ => (hl i).right (base_slow (hv i n a).slow))
  intro z hz ht
  obtain ⟨m,hm,h⟩ := batch_measure hs hs' hz ht hC
  have hd := dvd_mul_of_dvd_left (xq.trans (dvd_pow_self _ hm.ne')) z
  refine ⟨m,hm,fun a w hw => ?_⟩
  rw [show (fun n => Y n a)=(fun n => ∑ i : Cell L, basisY i*v i n a) by
    funext n;exact he n a,measure_vec hd]
  unfold x
  rw [measure_vec hd]
  exact link_sum univ (fun i _ => (hl i).right (h _ (hv i) w hw a))

def look (z : S) (w x : Row) (g : ℕ) := measure z w (fun n => x (n+g))
def offset (z : S) (w x : Row) (g : ℕ) := z^g*look z w x g-measure z w x

theorem look_step {z : S} (hz : X∣z) (w x : Row) (g : ℕ) :
    look z w x g=w 0*x g+z*look z w x (g+1)+z*look z (deltaW w) x (g+1) := by
  let f : Row := fun n => x (n+(g+1))
  have h := (fast_measure hz w (fun n => x (n+g))).sum.sum_add_tsum_nat_add 1
  simp only [sum_range_one,pow_zero,one_mul,zero_add] at h
  rw [look,measure,←h,add_assoc]
  congr 1
  rw [look,look,measure,measure,mul_ts z (fast_measure hz w f).sum,
    mul_ts z (fast_measure hz (deltaW w) f).sum,←((fast_measure hz w f).sum.mul_left z).tsum_add
      ((fast_measure hz (deltaW w) f).sum.mul_left z)]
  refine tsum_congr (fun n => ?_)
  rw [show n+1+g=n+(g+1) by omega,pow_succ]
  unfold deltaW f;ring

theorem offset_step {z : S} (hz : X∣z) (w x : Row) (g : ℕ) :
    offset z w x (g+1)=offset z w x g-z^g*(w 0*x g+z*look z (deltaW w) x (g+1)) := by
  rw [offset,offset,look_step hz w x g,pow_succ];ring

section Move
variable {s : ℝ} {P : Probe s} {z : S} {x y w : Row} {k : ℕ}

def views (P : Probe s) (z : S) (w x y : Row) :=
  ∀ g, links P (look z w x g) (look z w y g)
def offsets (P : Probe s) (z : S) (w x y : Row) :=
  ∀ g, links P (offset z w x g) (offset z w y g)

theorem offsets_of_delta (hz : X∣z) (hb : base s z)
    (hx : ∀ n, links P (x n) (y n)) (hw : poly (w 0)) (hv : views P z (deltaW w) x y) :
    offsets P z w x y := by
  intro g
  induction g with
  | zero =>
    simp only [offset,pow_zero,one_mul,look,add_zero,sub_self];exact link0
  | succ g ih =>
    rw [offset_step hz,offset_step hz]
    exact ih.sub ((((hx g).mul (base_poly hw)).add ((hv _).mul hb)).mul (hb.pow g))

theorem offsets.views_of (h : offsets P z w x y) (hb : base s z) (hn : z≠0)
    (hv : links P (measure z w x) (measure z w y)) : views P z w x y := by
  intro g
  exact links.cancel (hb.pow g) (pow_ne_zero _ hn) ((h g).cancel_sub hv)
theorem views_zero (h : height 0 w) : views P z w x y := by
  intro g
  simp only [look,measure,show ∀ n,w n=0 from h,mul_zero,zero_mul,tsum_zero]
  exact link0
theorem pass_views (hz : X∣z) (hb : base s z) (hn : z≠0)
    (hx : ∀ n, links P (x n) (y n)) (h : passes P z x y) (hw : height k w) :
    views P z w x y := by
  induction k generalizing w with
  | zero => exact views_zero hw
  | succ k ih =>
    exact (offsets_of_delta hz hb hx (hw.val 0) (ih (w:=deltaW w) hw.2)).views_of hb hn
      (h w ⟨_,hw⟩)

theorem passes.shift (h : passes P z x y) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (hx : ∀ n, links P (x n) (y n)) (g : ℕ) :
    passes P z (fun n => x (n+g)) (fun n => y (n+g)) := by
  intro w hw
  obtain ⟨k,hk⟩ := hw
  exact pass_views hz hb hn hx h hk g
end Move

theorem pcmb (N a : ℕ) : poly (comb N a) :=
  ((poly_one.sub (pq.pow _)).mul (poly_nat _)).sub ((pq.pow _).mul (poly_nat _))
theorem pwt (N g : ℕ) : poly (wtG N g) := by
  unfold wtG; split
  · exact pstep _
  · exact poly_zero
theorem pm (n : ℕ) : poly (q0^n) := pq.pow _
theorem pdif : poly (1-q0^2) := poly_one.sub (pm 2)
theorem pprod : poly (q0^2*(1-q0^2)) := (pm 2).mul pdif

section Eqns
variable {s : ℝ} {P : Probe s} {z : S} {x : Grid}
theorem stem.back (h : stem P x) (N a : ℕ) :
    links P (Layers.back Y N a) (Layers.back x N a) := by
  unfold Layers.back;split
  · exact link0
  · exact h _ _
theorem stem.err (h : stem P x) (N a : ℕ) : links P (Layers.err Y N a) (Layers.err x N a) := by
  have hf : links P (flux Y N) (flux x N) := link_sum (range 5)
    (fun g _ => (h _ _).mul (base_poly (pwt _ _)))
  have hm (g : ℕ) : links P (mix Y N a g) (mix x N a g) :=
    (((h _ _).mul (base_poly pdif)).add ((h _ _).mul (base_poly (pc₁ g)))).add
      ((h.back _ _).mul (base_poly (pc₂ g)))
  exact (((hf.mul (base_poly (pcmb _ _))).sub (link_sum (range 5)
    (fun g _ => (hm g).mul (base_poly (pwt _ _))))).add
      ((((h N a).mul (base_poly pdif)).sub ((h.back N a).mul (base_poly (pm 2)))).mul
        (base_poly pprod)))

theorem allPass.moved (h : allPass P z x) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (hx : stem P x) (g a : ℕ) :
    passes P z (fun i => Y (i+g) a) (fun i => x (i+g) a) :=
  (h a).shift hz hb hn (fun i => hx i a) g

theorem allPass.err (h : allPass P z x) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (hx : stem P x) (a : ℕ) :
    passes P z (fun i => Layers.err Y (i+2) a) (fun i => Layers.err x (i+2) a) := by
  have hv := h.moved hz hb hn hx
  have ht (g : ℕ) :
      passes P z (fun i => Layers.back Y (i+g) a) (fun i => Layers.back x (i+g) a) := by
    by_cases ha : a=0
    · simp only [Layers.back,ha,↓reduceIte];exact passes.zero
    · simp only [Layers.back,if_neg ha];exact hv g _
  have hf : passes P z (fun i => flux Y (i+2)) (fun i => flux x (i+2)) := by
    simp only [flux_ge]
    exact pass_sum (f:=fun g i => step g*Y (i+g) 0) (g:=fun g i => step g*x (i+g) 0)
      hz (range 5) (fun g _ => (hv g 0).mul hz (base_poly (pstep _)))
  have hc : passes P z (fun i => comb (i+2) a*flux Y (i+2))
      (fun i => comb (i+2) a*flux x (i+2)) := by
    have e (i : ℕ) (u : S) : comb (i+2) a*u=
        (1-q0^2)*(↑((i+3).choose (a+1))*u)-q0^2*(↑((i+3).choose a)*u) := by
      rw [comb,sub_mul,mul_assoc,mul_assoc]
    simp only [e]
    exact ((hf.weight (mark_binom 3 (a+1))).mul hz (base_poly pdif)).sub
      ((hf.weight (mark_binom 3 a)).mul hz (base_poly (pm 2))) hz
  have hm (g : ℕ) :
      passes P z (fun i => wtG (i+2) g*mix Y (i+2) a g)
        (fun i => wtG (i+2) g*mix x (i+2) a g) := by
    have ht' (i : ℕ) : wtG (i+2) g=step g := if_pos (by omega : 2 ≤ i+2+g)
    simp only [ht',mix,deps,show ∀ i, i+2+g-2=i+g from fun _ => by omega]
    exact ((((hv _ _).mul hz (base_poly pdif)).add
      ((hv _ _).mul hz (base_poly (pc₁ g))) hz).add
        ((ht _).mul hz (base_poly (pc₂ g))) hz).mul hz (base_poly (pstep g))
  have hl := pass_sum (f:=fun g i => wtG (i+2) g*mix Y (i+2) a g)
    (g:=fun g i => wtG (i+2) g*mix x (i+2) a g) hz (range 5) (fun g _ => hm g)
  exact (hc.sub hl hz).add ((((hv 2 a).mul hz (base_poly pdif)).sub
    ((ht 2).mul hz (base_poly (pm 2))) hz).mul hz (base_poly pprod)) hz

theorem stem.flux (h : stem P x) (N : ℕ) : links P (Layers.flux Y N) (Layers.flux x N) :=
  link_sum (range 5) (fun g _ => (h _ _).mul (base_poly (pwt _ _)))

def freeSrc (x : Grid) (N : ℕ) : S := if N=0 then 0-q0^4*x 0 0 else 0
theorem stem.src (h : stem P x) (N : ℕ) : links P (source N) (freeSrc x N) := by
  unfold source freeSrc
  split
  · have he : W 0=Y 0 0 := by rw [edge_zero];simp [W,size]
    rw [he]
    exact (links.base P (base_poly ((pdif.mul (poly_one.add pq)).mul pq))).sub
      ((h _ _).mul (base_poly (pm _)))
  exact link0

theorem stem.balance (h : stem P x) (N a : ℕ) :
    Den*((1-q0^2)*x N a-q0^2*Layers.back x N a) =
      (if a=0 then Layers.flux x N else 0) +
      ((if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0))*freeSrc x N +
      q0^N * Layers.err x N a := by
  have hl := (((h N a).mul (base_poly pdif)).sub
    ((h.back N a).mul (base_poly (pm 2)))).mul (base_poly pd)
  have e : links P (if a=0 then Layers.flux Y N else 0) (if a=0 then Layers.flux x N else 0) := by
    split
    · exact h.flux _
    · exact link0
  have p : poly ((if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0)) := by
    apply poly.sub
    · split <;> first | exact pdif | exact poly_zero
    · split <;> first | exact pm _ | exact poly_zero
  rw [angular] at hl
  exact hl.eq ((e.add ((h.src _).mul (base_poly p))).add ((h.err _ _).mul (base_poly (pm _))))

def weightG (g : ℕ) := (if g=2 then E else 0)-step g
theorem pg (g : ℕ) : poly (weightG g) := by
  apply poly.sub _ (pstep g)
  split
  · exact pe
  · exact poly_zero
def spine (x : Grid) : Row := fun n => x n 0
def loadG (x : Grid) (a : ℕ) : Row := fun n => err x (n+2) a
def bulk (x : Grid) :=
  (∀ n, q0^(n+2)*loadG x 0 n = ∑ g ∈ range 5,weightG g*spine x (n+g)) ∧
  ∀ n a, E*x (n+2) (a+1)=Den*q0^2*x (n+2) a+q0^(n+2)*loadG x (a+1) n

theorem bulk_of (x : Grid) (h : ∀ n a,
    Den*((1-q0^2)*x (n+2) a-q0^2*back x (n+2) a)=
      (if a=0 then flux x (n+2) else 0)+q0^(n+2)*err x (n+2) a) :
    bulk x := by
  constructor
  · intro n
    have e := h n 0
    rw [flux_ge] at e
    simp only [Layers.back,↓reduceIte,mul_zero,sub_zero] at e
    simp only [weightG,spine,loadG,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
      mem_range,show 2<5 by decide,↓reduceIte,E]
    linear_combination -e
  · intro n a
    have e := h n (a+1)
    simp only [Layers.back,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,zero_add] at e
    unfold E loadG
    linear_combination e
theorem Y_bulk : bulk Y := by apply bulk_of;intro n a;simpa [source] using angular (n+2) a
theorem stem.bulk (h : stem P x) : Layers.bulk x := by
  apply bulk_of;intro n a;simpa [freeSrc] using h.balance (n+2) a
end Eqns

def symbolG (z : S) := ∑ g ∈ range 5, weightG g*z^(4-g)
theorem symbolG_eq (z : S) : symbolG z =
    -(1-(1+q0^3)*z+q0^3*z^2)*(1-theta*z+q0^3*z^2) := by
  norm_num [symbolG,sum_range_succ,weightG,step,E,Den,theta]
  ring
theorem symbolG_one : symbolG 1=0 := by rw [symbolG_eq];ring
theorem symbolG_alpha : symbolG alpha=0 := by rw [symbolG_eq,alpha_eq,mul_zero]
theorem symbolG_ne {z : S} (hz : X∣z) : symbolG z≠0 := by
  intro e
  rw [symbolG_eq] at e
  have h := congrArg constantCoeff e
  simp [X_dvd_iff.mp hz] at h

section Test
variable {s : ℝ} {P : Probe s} {z : S} {x : Grid} {w : Row}
theorem symbolG_base (hz : base s z) : base s (symbolG z) := by
  rw [symbolG_eq,neg_mul,←zero_sub]
  have h : base s (q0^3*z^2) := (base_poly (pm 3)).mul (hz.pow 2)
  exact (base_poly poly_zero).sub
    (((base_one.sub ((base_poly (poly_one.add (pm 3))).mul hz)).add h).mul
      ((base_one.sub ((base_poly ptheta).mul hz)).add h))

def folded (x : Grid) (z : S) (w : Row) :=
  ∑ g ∈ range 5, weightG g*z^(4-g)*offset z w (spine x) g

theorem bulk.row (h : bulk x) (hz : X∣z) (w : Row) :
    q0^2*measure (q0*z) w (loadG x 0)=∑ g ∈ range 5, weightG g*look z w (spine x) g := by
  rw [←measure_q hz,show (fun n => q0^(n+2)*loadG x 0 n)=
    (fun n => ∑ g ∈ range 5,weightG g*spine x (n+g)) from funext h.1,
    measure_sum hz w _ (fun g n => weightG g*spine x (n+g))]
  exact sum_congr rfl (fun g _ => measure_mul hz _ _ _)

theorem bulk.spine_sum (h : bulk x) (hz : X∣z) (w : Row) :
    symbolG z*measure z w (spine x)=z^4*(q0^2*measure (q0*z) w (loadG x 0))-folded x z w := by
  rw [h.row hz,symbolG,folded,sum_mul,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl (fun g hg => ?_)
  have e : z^(4-g)*z^g=z^4 := by rw [←pow_add,Nat.sub_add_cancel (by have := mem_range.mp hg;omega)]
  unfold offset
  linear_combination weightG g*look z w (spine x) g*e

theorem bulk.up (h : bulk x) (hz : X∣z) (w : Row) (a : ℕ) :
    E*look z w (fun n => x n (a+1)) 2=Den*q0^2*look z w (fun n => x n a) 2+
      q0^2*measure (q0*z) w (loadG x (a+1)) := by
  rw [look,look,←measure_mul hz,←measure_mul hz,←measure_q hz,←measure_add hz]
  exact congrArg (measure z w) (funext (fun n => h.2 n a))

theorem stem.at_load (h : stem P x) (hb : base s z) (hn : z≠0)
    (ht : allPass P (q0*z) x) (a : ℕ) : passes P (q0*z) (loadG Y a) (loadG x a) :=
  ht.err (dvd_mul_of_dvd_left xq _) (base_q.mul hb) (mul_ne_zero q_ne hn) h a

theorem stem.on_spine (h : stem P x) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (ht : allPass P (q0*z) x) (k : ℕ) (hw : height k w) :
    views P z w (spine Y) (spine x) := by
  induction k generalizing w with
  | zero => exact views_zero hw
  | succ k ih =>
    have ho := offsets_of_delta hz hb (fun i => show links P (spine Y i) (spine x i) from h i 0)
      (hw.val _) (ih (w:=deltaW w) hw.2)
    apply ho.views_of hb hn
    apply links.cancel (symbolG_base hb) (symbolG_ne hz)
    rw [Y_bulk.spine_sum hz,h.bulk.spine_sum hz]
    exact (((h.at_load hb hn ht 0 w ⟨_,hw⟩).mul (base_poly (pm _))).mul (hb.pow _)).sub
      (link_sum (range 5) (fun g _ => (ho g).mul ((base_poly (pg _)).mul (hb.pow _))))

theorem stem.descend (h : stem P x) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (ht : allPass P (q0*z) x) : allPass P z x := by
  intro a
  induction a with
  | zero =>
    intro w hw
    obtain ⟨k,hk⟩ := hw
    exact h.on_spine hz hb hn ht _ hk 0
  | succ a ih =>
    have h₂ (w : Row) (hw : mark w) :
        links P (look z w (fun n => Y n (a+1)) 2) (look z w (fun n => x n (a+1)) 2) := by
      apply links.cancel (base_poly pe) en
      rw [Y_bulk.up hz,h.bulk.up hz]
      exact ((ih.shift hz hb hn (fun i => h i a) 2 _ hw).mul
        (base_poly (pd.mul (pm 2)))).add ((h.at_load hb hn ht _ w hw).mul (base_poly (pm 2)))
    suffices hv : ∀ (k : ℕ) (w : Row), height k w →
        views P z w (fun n => Y n (a+1)) (fun n => x n (a+1)) by
      rintro w ⟨k,hk⟩;exact hv _ _ hk 0
    intro k
    induction k with
    | zero => exact fun w hw => views_zero hw
    | succ k hk =>
      intro w hw
      have ho := offsets_of_delta hz hb (x:=fun i => Y i (a+1)) (y:=fun i => x i (a+1))
        (fun i => h i (a+1)) (hw.val _) (hk _ hw.2)
      apply ho.views_of hb hn
      have hv := ((h₂ w ⟨_,hw⟩).mul (hb.pow 2)).sub (ho 2)
      simpa only [offset,sub_sub_cancel] using hv

theorem stem.at_root (h : stem P x) (ht : starts P x) (hb : base s z) (hr : Root z) :
    passes P (q0*z) (loadG Y 0) (loadG x 0) := by
  obtain ⟨m,hm,he⟩ := ht z hb hr
  apply h.at_load hb hr.ne
  suffices hv : ∀ i : ℕ, allPass P (q0^(i+1)*z) x → allPass P (q0*z) x by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    subst m;exact hv i he
  intro i
  induction i with
  | zero => simpa
  | succ i ih =>
    intro hv
    apply ih
    apply h.descend (dvd_mul_of_dvd_left (xq.trans (dvd_pow_self _ (by omega))) _)
      ((base_q.pow _).mul hb) (mul_ne_zero (pow_ne_zero _ q_ne) hr.ne)
    rw [pow_succ',mul_assoc] at hv
    exact hv
end Test

/- The actual path series can be evaluated at both roots. Two boundary
   identities force the homogeneous image under the projection to vanish. -/

def cutSum (x : Grid) (z : S) (g : ℕ) :=
  ∑ i ∈ range g,z^i*spine x i
def fringe (x : Grid) (z : S) :=
  ∑ g ∈ range 5,weightG g*z^(4-g)*cutSum x z g
def rootTerm (x : Grid) (z : S) :=
  z^4*(q0^2*measure (q0*z) 1 (loadG x 0))+fringe x z

theorem fastY (z : S) (g : ℕ) : fast (fun n => z^n*spine Y (n+g)) :=
  fun n => dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : n ≤ 3*(n+g))).trans
    (Y_div (n+g) 0)) _

theorem sum_load (z : S) :
    q0^2*measure (q0*z) 1 (loadG Y 0)=
      ∑ g ∈ range 5,weightG g*∑' n,z^n*spine Y (n+g) := by
  have e (g : ℕ) : weightG g*(∑' n,z^n*spine Y (n+g))=∑' n,weightG g*(z^n*spine Y (n+g)) :=
    mul_ts _ (fastY z g).sum
  simp_rw [e]
  rw [measure,mul_ts _ (fast_measure (dvd_mul_of_dvd_left xq z) 1 (loadG Y 0)).sum,
    ←Summable.tsum_finsetSum (f:=fun g n => weightG g*(z^n*spine Y (n+g)))
      (s:=range 5) (fun g _ => (fastY z g).sum.mul_left (weightG g))]
  refine tsum_congr (fun n => ?_)
  change q0^2*((q0*z)^n*1*loadG Y 0 n)=_
  rw [show q0^2*((q0*z)^n*1*loadG Y 0 n)=z^n*(q0^(n+2)*loadG Y 0 n) by
    rw [pow_add,mul_pow];ring,Y_bulk.1 n,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem cutSum_id (z : S) (g : ℕ) :
    z^g*(∑' n, z^n*spine Y (n+g))+cutSum Y z g=∑' n,z^n*spine Y n := by
  rw [mul_ts _ (fastY z g).sum,cutSum,add_comm]
  have hs : Summable (fun n => z^n*spine Y n) := (fastY z 0).sum
  rw [←hs.sum_add_tsum_nat_add g]
  congr 1
  exact tsum_congr (fun n => by rw [pow_add];ring)

theorem rootTerm_zero {z : S} (hz : symbolG z=0) : rootTerm Y z=0 := by
  rw [rootTerm,sum_load,fringe,mul_sum,←sum_add_distrib]
  have e : (∑ g ∈ range 5,weightG g*z^(4-g)*(∑' n,z^n*spine Y n))=0 := by
    rw [←sum_mul,←symbolG,hz,zero_mul]
  rw [←e]
  apply sum_congr rfl
  intro g hg
  rw [←cutSum_id z g]
  have h : z^(4-g)*z^g=z^4 := by rw [←pow_add,Nat.sub_add_cancel (by have := mem_range.mp hg;omega)]
  rw [←h]
  ring

theorem stem.fringe {s : ℝ} {P : Probe s} {x : Grid} {z : S}
    (h : stem P x) (hb : base s z) : links P (Layers.fringe Y z) (Layers.fringe x z) := by
  have hc (g : ℕ) : links P (cutSum Y z g) (cutSum x z g) :=
    link_sum (range g) (fun i _ => (h i 0).mul (hb.pow _))
  exact link_sum (range 5) (fun g _ => (hc g).mul ((base_poly (pg g)).mul (hb.pow _)))

theorem stem.root {s : ℝ} {P : Probe s} {x : Grid} {z : S} (h : stem P x)
    (ht : starts P x) (hb : base s z) (hr : Root z) (he : symbolG z=0) : rootTerm x z=0 := by
  have hv : links P (rootTerm Y z) (rootTerm x z) :=
    (((h.at_root ht hb hr 1 mark_one).mul (base_poly (pm 2))).mul (hb.pow 4)).add (h.fringe hb)
  rw [rootTerm_zero he] at hv
  exact hv.eq link0

def balanced (x : Grid) := ∀ N a,
  Den*((1-q0^2)*x N a-q0^2*back x N a) =
    (if a=0 then flux x N else 0) +
    ((if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0))*freeSrc x N +
    q0^N * err x N a
def rescale (c : S) (x : Grid) : Grid := fun i j => c*x i j
theorem scale_back (c : S) (x : Grid) (j i : ℕ) :
    back (rescale c x) j i=c*back x j i := by
  unfold Layers.back;split <;> simp [rescale]
theorem scale_flux (c : S) (x : Grid) (j : ℕ) :
    flux (rescale c x) j=c*flux x j := by
  simp only [flux,rescale,mul_left_comm (wtG j _) c,mul_sum]
theorem scale_err (c : S) (x : Grid) (j i : ℕ) :
    err (rescale c x) j i=c*err x j i := by
  have m (u v : S) : u*(c*v)=c*(u*v) := mul_left_comm _ _ _
  have hm (j i g : ℕ) : mix (rescale c x) j i g=c*mix x j i g := by
    simp only [mix,scale_back,rescale,m,mul_add]
  simp only [err,scale_flux,hm,scale_back,rescale,m,mul_sub,mul_sum,mul_add]

theorem scale_bal {c : S} (hc : c≠0) {x : Grid} (h : balanced (rescale c x)) : balanced x := by
  intro j i
  apply mul_left_cancel₀ hc
  have m (u v : S) : u*(c*v)=c*(u*v) := mul_left_comm _ _ _
  have he : freeSrc (rescale c x) j=c*freeSrc x j := by
    unfold freeSrc
    split <;> simp [rescale,m]
  simpa only [he,scale_err,scale_flux,scale_back,rescale,m,mul_sub,mul_add,mul_ite,mul_zero] using h j i

theorem scale_root {c : S} (hc : c≠0) {x : Grid} {z : S}
    (h : rootTerm (rescale c x) z=0) : rootTerm x z=0 := by
  have hd := dvd_mul_of_dvd_left xq z
  have he : measure (q0*z) 1 (loadG (rescale c x) 0)=c*measure (q0*z) 1 (loadG x 0) := by
    rw [←measure_mul hd]
    exact congrArg (measure _ _) (funext fun i => scale_err c x (i+2) 0)
  have m (u v : S) : u*(c*v)=c*(u*v) := mul_left_comm _ _ _
  apply mul_left_cancel₀ hc
  simpa only [rootTerm,he,fringe,cutSum,spine,rescale,m,mul_sum,mul_add,mul_zero] using h

theorem cc_q : constantCoeff q0=0 := X_dvd_iff.mp xq
theorem cc_den : constantCoeff Den=1 := by simp [Den,cc_q]
theorem cc_step (g : ℕ) (hg : g<5) : constantCoeff (step g)=if g=4 then 1 else 0 := by
  interval_cases g <;> norm_num [step,cc_q]
theorem cc_wt (N g : ℕ) (hg : g<5) :
    constantCoeff (wtG N g)=if g=4 then 1 else 0 := by
  unfold wtG
  split
  · exact cc_step _ hg
  · rw [map_zero,if_neg (by omega)]
theorem cc_wt_sum (N : ℕ) (f : Row) :
    constantCoeff (∑ g ∈ range 5,wtG N g*f g)=constantCoeff (f 4) := by
  rw [map_sum,sum_eq_single_of_mem 4 (by simp)]
  · rw [map_mul,cc_wt _ _ (by decide),if_pos rfl,one_mul]
  intro g hg h
  rw [map_mul,cc_wt _ _ (mem_range.mp hg),if_neg h,zero_mul]
theorem cc_flux (x : Grid) (N : ℕ) : constantCoeff (flux x N)=constantCoeff (x (N+2) 0) := by
  rw [flux,cc_wt_sum N (fun g => x (deps N g) 0),deps,show N+4-2=N+2 by omega]
theorem cc_pos {x : Grid} (h : balanced x) {N : ℕ} (hn : 0<N) (a : ℕ) :
    constantCoeff (x N a)=if a=0 then constantCoeff (x (N+2) 0) else 0 := by
  have e := congrArg constantCoeff (h N a)
  by_cases ha : a=0 <;> simpa [cc_den,cc_q,zero_pow hn.ne',freeSrc,hn.ne',cc_flux,ha] using e

theorem cc_root {x : Grid} {z : S} (h : rootTerm x z=0) (hz : constantCoeff z^2=1) :
    constantCoeff (x 2 0)+constantCoeff z*constantCoeff (x 3 0)=0 := by
  have e := congrArg constantCoeff h
  have h' : constantCoeff z^3=constantCoeff z := by rw [pow_succ,hz,one_mul]
  norm_num [rootTerm,fringe,cutSum,spine,weightG,E,cc_den,cc_q,sum_range_succ,
    cc_step,step,hz,h'] at e
  linarith

theorem cc_vanish {x : Grid} (h : balanced x) (h₁ : rootTerm x 1=0)
    (h₂ : rootTerm x alpha=0) (N a : ℕ) : constantCoeff (x N a)=0 := by
  have h₃ := cc_root h₁ (by simp)
  have h₄ := cc_root h₂ (by rw [alpha_const];norm_num)
  rw [map_one,one_mul] at h₃
  rw [alpha_const,neg_one_mul] at h₄
  have hn (n : ℕ) (hk : 0<n) : constantCoeff (x n 0)=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hi : n ≤ 3
      · interval_cases n
        · have e := cc_pos h (by decide : 0<1) 0
          rw [if_pos rfl] at e
          change constantCoeff (x 1 0)=constantCoeff (x 3 0) at e
          linarith
        · linarith
        · linarith
      · have e := cc_pos h (by omega : 0<n-2) 0
        rw [if_pos rfl,Nat.sub_add_cancel (by omega)] at e
        exact e.symm.trans (ih (n-2) (by omega) (by omega))
  have hp (n i : ℕ) (hk : 0<n) : constantCoeff (x n i)=0 := by
    rw [cc_pos h hk,hn _ (by omega),ite_self]
  by_cases hN : N=0
  · subst N
    have he : constantCoeff (err x 0 a)=0 := by
      rw [err,map_add,map_sub,map_mul,cc_flux,hn _ (by omega),
        cc_wt_sum 0 (fun g => mix x 0 a g)]
      have hm : constantCoeff (mix x 0 a 4)=0 := by
        rw [mix,show deps 0 4=2 by rfl]
        unfold Layers.back
        split <;> simp [hp 2 _ (by decide)]
      simp [hm,cc_q]
    have hf := congrArg constantCoeff (h 0 a)
    have src0 : constantCoeff (freeSrc x 0)=0 := by simp [freeSrc,cc_q]
    simp only [map_add,map_mul,map_sub,cc_den,cc_q,map_pow,map_one,he,src0,mul_zero,add_zero] at hf
    by_cases ha : a=0 <;> simpa [cc_flux,hn 2 (by decide),ha] using hf
  · exact hp _ _ (by omega)

theorem vanish {x : Grid} (h : balanced x) (h₁ : rootTerm x 1=0)
    (h₂ : rootTerm x alpha=0) : x=0 := by
  have hv (k : ℕ) : ∀ i j, (X:S)^k ∣ x i j := by
    induction k with
    | zero => simp
    | succ k ih =>
      choose y hy using ih
      have hx : x=rescale (X^k) y := funext (fun i => funext (hy i))
      rw [hx] at h h₁ h₂ ⊢
      have ht : (X:S)^k ≠ 0 := pow_ne_zero _ X_ne_zero
      intro i j
      rw [pow_succ]
      exact mul_dvd_mul (dvd_refl _) (X_dvd_iff.mpr (cc_vanish (scale_bal ht h)
        (scale_root ht h₁) (scale_root ht h₂) i j))
  funext i j
  exact by_powers (fun k => by simpa using hv k i j)

theorem H_local (s : ℝ) (hs : 0<s) (hs' : s<1) : locAlong s (toQ disc) (toQ Hser) := by
  obtain ⟨P,x,h,ht⟩ := probe_exists hs hs'
  have he := vanish h.balance (h.root ht base_one root_one symbolG_one)
    (h.root ht base_alpha root_alpha symbolG_alpha)
  have hv : base s (V0 (0,0)) := by
    apply P.detect
    have e := h 0 0
    rw [links,he,Pi.zero_apply,Pi.zero_apply,map_zero,edge_zero] at e
    exact e
  apply base.loc
  have hp : 1+q0≠0 := by intro e;simpa [cc_q] using congrArg constantCoeff e
  apply (base_one.add base_q).cancel hp
  rw [q0,H_origin]
  exact ((base_one.add base_q).pow _).add ((base_poly (poly_X.pow 4)).mul hv)
theorem solved : ¬ IsPRecursive seqP := by
  exact via_square (Q_ne disc_ne) (by rw [←map_pow];exact Q_poly disc_sq) (to_along H_local)

end Layers
end
end Avoidance

theorem OMA.solution : type_of% @OMA.S_oeis_a053617.main := by
  exact Avoidance.Layers.solved
