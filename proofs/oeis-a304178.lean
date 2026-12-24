import OMAStatements.S_oeis_a304178

/-!
# Claesson's Conjecture 3.12

Credit: @brennanmceachran (Codex).
Source of the conjecture: Anders Claesson, From Hertzsprung's problem to pattern-rewriting systems.
The border recursion is related to Halava, Harju and Ilie, Periods and binary words.
Here a root of unity allows the binary representative to retain palindromic symmetry.
-/

/- Choose a constant middle block with no rotational symmetry using a primitive root of unity. -/
namespace ClaessonProof
open Finset

def pad (v : ℕ → Bool) (b : ℕ) (c : Bool) (i : ℕ) := if i < b then v i else c

def Cyclic (p q : ℕ) (w : ℕ → Bool) := ∀ i < p, w ((i+q)%p) = w i

private noncomputable def weight (z : ℂ) (p : ℕ) (w : ℕ → Bool) :=
  ∑ i ∈ range p, (if w i then (1 : ℂ) else 0) * z^i

private theorem weight_rotation {z : ℂ} {p q : ℕ} (hz : IsPrimitiveRoot z p)
    (hq : 0 < q) (hl : q < p) (w : ℕ → Bool) (h : Cyclic p q w) : weight z p w = 0 := by
  classical
  haveI : NeZero p := ⟨by omega⟩
  let f (i : Fin p) := (if w i.val then (1 : ℂ) else 0) * z^i.val
  let j : Fin p := ⟨q,hl⟩
  have rotate (i : Fin p) : f (i+j) = f i * z^q := by
    change (if w ((i.val+q)%p) then (1 : ℂ) else 0) * z^((i.val+q)%p) = _
    rw [h _ i.isLt]
    have hpow : z^((i.val+q)%p) = z^(i.val+q) := by simpa only [← hz.eq_orderOf] using pow_mod_orderOf z (i.val+q)
    rw [hpow,pow_add]
    dsimp [f]
    ring
  have sumrot := Equiv.sum_comp (Equiv.addRight j) f
  change (∑ i : Fin p, f (i+j)) = ∑ i : Fin p, f i at sumrot
  simp_rw [rotate] at sumrot
  rw [← sum_mul] at sumrot
  have hzero : (∑ i : Fin p, f i) * (z^q-1) = 0 := by rw [mul_sub,mul_one,sumrot,sub_self]
  have hv := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by omega) hl))
  unfold weight
  rw [← Fin.sum_univ_eq_sum_range (fun i => (if w i then (1 : ℂ) else 0) * z^i) p]
  exact hv

theorem primitive_pad (v : ℕ → Bool) {b p : ℕ} (hb : 0<b) (hp : b<p) :
    ∃ c : Bool, ∀ q, 0<q → q<p → ¬ Cyclic p q (pad v b c) := by
  classical
  let z := Complex.exp (2 * Real.pi * Complex.I / p)
  have hz : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp p (by omega)
  have hdiff : weight z p (pad v b true) - weight z p (pad v b false) =
      z^b * (∑ j ∈ range (p-b), z^j) := by
    unfold weight
    conv_lhs => rw [show p=b+(p-b) by omega]
    simp only [sum_range_add]
    simp_rw [show ∀ j, pad v b true (b+j)=true from fun j => if_neg (by omega),
      show ∀ j, pad v b false (b+j)=false from fun j => if_neg (by omega)]
    have hs : (∑ i ∈ range b, (if pad v b true i then (1 : ℂ) else 0)*z^i) =
        ∑ i ∈ range b, (if pad v b false i then (1 : ℂ) else 0)*z^i := by
      apply sum_congr rfl
      intro i hi
      simp [pad, mem_range.mp hi]
    rw [hs,Finset.mul_sum]
    simp [pow_add]
  have hgeom : (∑ j ∈ range (p-b), z^j) ≠ 0 := by
    intro h
    have he := geom_sum_mul z (p-b)
    rw [h,zero_mul] at he
    exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.mp he.symm)
  have hz0 : z≠0 := Complex.exp_ne_zero _
  have hn : weight z p (pad v b true) ≠ weight z p (pad v b false) :=
    sub_ne_zero.mp (hdiff ▸ mul_ne_zero (pow_ne_zero _ hz0) hgeom)
  have hex : ∃ c : Bool, weight z p (pad v b c) ≠ 0 := by
    by_cases ht : weight z p (pad v b true)=0
    · exact ⟨false,fun hf => hn (ht.trans hf.symm)⟩
    · exact ⟨true,ht⟩
  obtain ⟨c,hc⟩ := hex
  exact ⟨c,fun q hq hl h => hc (weight_rotation hz hq hl _ h)⟩
end ClaessonProof

/- Transfer the periods of an overlapping border, including periods shorter than the overlap shift. -/
open OMA.S_oeis_a304178
namespace ClaessonProof

theorem per_mod {α : Type*} {N p : ℕ} {w : Word α} (hp : 0 < p)
    (h : Period N w p) (i : ℕ) (hi : i < N) : w i = w (i%p) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hl : i < p
    · rw [Nat.mod_eq_of_lt hl]
    · have he : i-p+p=i := by omega
      have s := h (i-p) (by omega)
      rw [he] at s
      calc
        _ = w (i-p) := s
        _ = w ((i-p)%p) := ih (i-p) (by omega) (by omega)
        _ = _ := by conv_rhs => rw [← he, Nat.add_mod_right]

theorem large_period_iff {α : Type*} {w : Word α} {b p q : ℕ}
    (h : Period (p+b) w p) (hq : p ≤ q) : Period (p+b) w q ↔ Period b w (q-p) := by
  constructor <;> intro hq' i hi
  · have eq := h (i+(q-p)) (by omega)
    have he : i+(q-p)+p=i+q := by omega
    rw [he] at eq
    exact eq.symm.trans (hq' i (by omega))
  · have eq := h (i+(q-p)) (by omega)
    have he : i+(q-p)+p=i+q := by omega
    rw [he] at eq
    exact eq.trans (hq' i (by omega))

theorem prefix_per_iff {α : Type*} {v w : Word α} {b q : ℕ}
    (h : ∀ i < b, v i = w i) : Period b v q ↔ Period b w q := by
  constructor <;> intro hh i hi
  · simpa only [h _ hi,h _ (show i < b by omega)] using hh i hi
  · rw [h _ hi,h _ (by omega)]
    exact hh i hi

theorem glued_pal {α : Type*} {w : Word α} {p b : ℕ}
    (hp : Period (p+b) w p) (hs : Pal b w) (hm : ∀ (i : ℕ), b ≤ i → i < p → w (p+b-1-i)=w i) :
    Pal (p+b) w := by
  intro i hi
  by_cases h : i < b
  · have h1 := hp (b-1-i) (by omega)
    rw [show b-1-i+p=p+b-1-i by omega] at h1
    exact h1.trans (hs i h)
  · by_cases h2 : p ≤ i
    · have h1 := hp (i-p) (by omega)
      rw [show i-p+p=i by omega] at h1
      have hh := hs (i-p) (by omega)
      rw [show b-1-(i-p)=p+b-1-i by omega] at hh
      exact hh.trans h1.symm
    · exact hm i (by omega) (by omega)

theorem long_overlap {α β : Type*} {u : Word α} {v : Word β} {b p q : ℕ}
    (hp : 0 < p) (hb : p ≤ b) (hq : 0 < q) (hqp : q < p)
    (hu : Period (p+b) u p) (hv : Period (p+b) v p) (hvq : Period (p+b) v q)
    (matchPer : ∀ r, Period b v r → Period b u r) : Period (p+b) u q := by
  have uf : Period b u q := matchPer q (fun i hi => hvq i (by omega))
  have ur : Period b u (p-q) := by
    apply matchPer
    intro i hi
    have hf := hvq (i+(p-q)) (by omega)
    rw [show i+(p-q)+q=i+p by omega] at hf
    exact hf.symm.trans (hv i (by omega))
  intro i hi
  let j := i%p
  have hj : j < p := Nat.mod_lt _ hp
  have eq := per_mod hp hu (i+q) hi
  rw [per_mod hp hu i (by omega),eq]
  change u ((i+q)%p)=u j
  have hmod : (i+q)%p=(j+q)%p := (Nat.mod_add_mod i p q).symm
  rw [hmod]
  by_cases hc : j+q < p
  · rw [Nat.mod_eq_of_lt hc]
    exact uf j (by omega)
  · have he : (j+q)%p=j+q-p := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [he]
    have hh := ur (j+q-p) (by omega)
    rw [show j+q-p+(p-q)=j by omega] at hh
    exact hh.symm
end ClaessonProof

/- Induct on the longest proper border to realize every endpoint-equal word by a binary palindrome. -/
open OMA.S_oeis_a304178
namespace ClaessonProof

private theorem short_period {p b q : ℕ} (hb : 0 < b) (hbp : b < p) (hq : 0 < q) (hqp : q < p)
    (v : Word Bool) (c : Bool) (aper : ∀ k, 0 < k → k < p → ¬ Cyclic p k (pad v b c)) :
    ¬ Period (p+b) (fun i => pad v b c (i%p)) q := by
  intro period
  by_cases hqb : q ≤ b
  · apply aper q hq hqp
    intro i hi
    simpa [Nat.mod_eq_of_lt hi] using period i (by omega)
  · have allc (i : ℕ) (hi : i < b) : v i=c := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        have s := period i (by omega)
        change pad v b c ((i+q)%p)=pad v b c (i%p) at s
        rw [Nat.mod_eq_of_lt (by omega : i < p),show pad v b c i=v i from if_pos hi] at s
        rw [← s]
        by_cases hlt : i+q < p
        · rw [Nat.mod_eq_of_lt hlt]
          exact if_neg (by omega)
        · have he : (i+q)%p=i+q-p := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
          rw [he,show pad v b c (i+q-p)=v (i+q-p) from if_pos (by omega)]
          exact ih _ (by omega) (by omega)
    apply aper 1 (by omega) (by omega)
    have hconst (i : ℕ) : pad v b c i=c := by
      by_cases hi : i < b
      · simpa [pad,hi] using allc i hi
      · simp [pad,hi]
    exact fun i _ => (hconst _).trans (hconst i).symm

theorem palindrome_image {α : Type*} {N : ℕ} (w : Word α) (hN : 0 < N) (hend : w (N-1)=w 0) :
    ∃ v : Word Bool, Pal N v ∧ ∀ q, Period N v q ↔ Period N w q := by
  classical
  induction N using Nat.strong_induction_on generalizing w with
  | h N ih =>
    by_cases h1 : N=1
    · subst N
      refine ⟨fun _ => false,fun _ _ => rfl,?_⟩
      intro q
      constructor
      · intro _ i hi
        have : i+q=i := by omega
        rw [this]
      · intro _ i hi
        rfl
    have existsP : ∃ p, 0 < p ∧ Period N w p := ⟨N-1,by omega,by
      intro i hi
      have : i=0 := by omega
      simpa [this] using hend⟩
    let p := Nat.find existsP
    have hpos : 0 < p := (Nat.find_spec existsP).1
    have hp : Period N w p := (Nat.find_spec existsP).2
    have hmin (q : ℕ) (h : 0 < q) (hq : Period N w q) : p ≤ q := Nat.find_min' existsP ⟨h,hq⟩
    have hsmall : p ≤ N-1 := hmin _ (by omega) (by
      intro i hi
      have : i=0 := by omega
      simpa [this] using hend)
    let b := N-p
    have hlen : N=p+b := by dsimp [b]; omega
    have hb : 0 < b := by omega
    have endb : w (b-1)=w 0 := by
      have he := hp (b-1) (by omega)
      rw [show b-1+p=N-1 by omega] at he
      exact he.symm.trans hend
    obtain ⟨v,pal,matchPer⟩ := ih b (by omega) w hb endb
    rw [hlen] at hp ⊢
    have finish (u : Word Bool) (pref : ∀ i < b,u i=v i) (up : Period (p+b) u p)
        (mid : ∀ (i : ℕ), b ≤ i → i < p → u (p+b-1-i)=u i)
        (noextra : ∀ q, 0 < q → q < p → ¬ Period (p+b) u q) :
        Pal (p+b) u ∧ ∀ q, Period (p+b) u q ↔ Period (p+b) w q := by
      have pu : Pal b u := fun i hi => (pref _ (by omega)).trans ((pal i hi).trans (pref i hi).symm)
      refine ⟨glued_pal up pu mid,?_⟩
      intro q
      by_cases hq : p ≤ q
      · rw [large_period_iff up hq,large_period_iff hp hq,prefix_per_iff pref,matchPer]
      · by_cases hz : q=0
        · subst q
          exact ⟨fun _ i _ => rfl,fun _ i _ => rfl⟩
        · have hnot : ¬Period (p+b) w q := by
            intro hw
            rw [← hlen] at hw
            have := hmin q (by omega) hw
            omega
          exact iff_of_false (noextra q (by omega) (by omega)) hnot
    by_cases hl : p ≤ b
    · let u : Word Bool := fun i => v (i%p)
      have up : Period (p+b) u p := fun i _ => by simp [u]
      have pref : ∀ i < b,u i=v i := by
        intro i hi
        exact (per_mod hpos ((matchPer p).mpr (fun j hj => hp j (by omega))) i hi).symm
      refine ⟨u,finish u pref up (fun i hi hj => by omega) ?_⟩
      intro q hq hqp huq
      have huw := long_overlap hpos hl hq hqp hp up huq (fun r h => (matchPer r).mp ((prefix_per_iff pref).mp h))
      rw [← hlen] at huw
      have := hmin q hq huw
      omega
    · obtain ⟨c,hc⟩ := primitive_pad v hb (by omega : b < p)
      let u : Word Bool := fun i => pad v b c (i%p)
      have up : Period (p+b) u p := fun i _ => by simp [u]
      have pref : ∀ i < b,u i=v i := fun i hi => by simp [u,pad,Nat.mod_eq_of_lt (by omega : i < p),hi]
      refine ⟨u,finish u pref up ?_ (fun q hq hqp => short_period hb (by omega) hq hqp v c hc)⟩
      intro i hi hj
      have hl' : p+b-1-i < p := by omega
      have hb' : ¬ p+b-1-i < b := by omega
      simp [u,pad,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl',hb',show ¬i < b by omega]
end ClaessonProof

/- Integrate the displacement of a permutation to encode all upward shifts as word periods. -/
open OMA.S_oeis_a304178 Finset
namespace ClaessonProof

theorem entry_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i<n) : entry π i<n := by
  simpa [entry,hi] using (π ⟨i,hi⟩).isLt

theorem entry_inj {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : ℕ}
    (hi : i<n) (hj : j<n) (h : entry π i=entry π j) : i=j := by
  simp only [entry,dif_pos hi,dif_pos hj] at h
  exact congrArg Fin.val (π.injective (Fin.ext h))

theorem range_image {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk : k≤n)
    (h : ∀ i<k,entry π i<k) : (range k).image (entry π)=range k := by
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_image.mp hx with ⟨i,hi,rfl⟩
    exact mem_range.mpr (h _ (mem_range.mp hi))
  · apply le_of_eq
    symm
    apply card_image_of_injOn
    intro i hi j hj he
    exact entry_inj π (lt_of_lt_of_le (mem_range.mp hi) hk) (lt_of_lt_of_le (mem_range.mp hj) hk) he

theorem up_prefix {n p : ℕ} {π : Equiv.Perm (Fin n)} (hp : p≤n) (up : Up π p) :
    ∀ i<p, entry π i<p := by
  have hj (j : ℕ) (h : j<n-p) : entry π j<n-p := by
    have he := up j (by omega)
    have hb := entry_lt π (show j+p<n by omega)
    omega
  have im := range_image π (Nat.sub_le n p) hj
  intro i hi
  by_contra! hg
  have en := entry_lt π (show i<n by omega)
  have hm : entry π i-p ∈ (range (n-p)).image (entry π) := by rw [im]; exact mem_range.mpr (by omega)
  rcases mem_image.mp hm with ⟨j,hj',he⟩
  have jlt := mem_range.mp hj'
  have ej := up j (by omega)
  have ij := entry_inj π (show j+p<n by omega) (show i<n by omega) (show entry π (j+p)=entry π i by omega)
  omega

def height {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : ℤ :=
  ∑ j ∈ range i, ((entry π j : ℤ)-j)

theorem height_at_cut {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk : k≤n)
    (h : ∀ i<k,entry π i<k) : height π k=0 := by
  classical
  have im := range_image π hk h
  have hinj : Set.InjOn (entry π) (↑(range k)) := fun i hi j hj he =>
    entry_inj π (lt_of_lt_of_le (mem_range.mp hi) hk) (lt_of_lt_of_le (mem_range.mp hj) hk) he
  unfold height
  rw [sum_sub_distrib,sub_eq_zero]
  calc
    _ = ∑ j ∈ (range k).image (entry π), (j : ℤ) := by rw [sum_image (fun i hi j hj he => hinj hi hj he)]
    _ = _ := by rw [im]

theorem period_height {n p : ℕ} (π : Equiv.Perm (Fin n)) (hp : p≤n) :
    Period (n+1) (height π) p ↔ Up π p := by
  constructor
  · intro h i hi
    have h₁ := h i (by omega)
    have h₂ := h (i+1) (by omega)
    rw [show i+1+p=i+p+1 by omega] at h₂
    simp only [height,sum_range_succ] at h₂
    unfold height at h₁
    omega
  · intro hup i hi
    induction i with
    | zero =>
      simpa [height] using height_at_cut π hp (up_prefix hp hup)
    | succ i ih =>
      have prev := ih (by omega)
      have hu := hup i (by omega)
      rw [show i+1+p=i+p+1 by omega]
      simp only [height,sum_range_succ]
      unfold height at prev
      omega

theorem height_end {n : ℕ} (π : Equiv.Perm (Fin n)) : height π n=height π 0 := by
  simpa [height] using height_at_cut π le_rfl (fun _ hi => entry_lt π hi)
end ClaessonProof

/- Upward and downward overlaps cannot coexist. Complement the values to orient all overlaps upwards. -/
open OMA.S_oeis_a304178 Finset
namespace ClaessonProof

def compl {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := π.trans Fin.revPerm

theorem compl_entry {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i<n) :
    entry (compl π) i=n-1-entry π i := by
  simp [entry,hi,compl,Fin.revPerm,Fin.rev]; omega

theorem compl_up {n p : ℕ} (π : Equiv.Perm (Fin n)) : Up (compl π) p ↔ Down π p := by
  constructor <;> intro h i hi
  · have he := h i hi
    rw [compl_entry _ hi,compl_entry _ (by omega)] at he
    have := entry_lt π hi
    have := entry_lt π (show i<n by omega)
    omega
  · rw [compl_entry _ hi,compl_entry _ (by omega)]
    have he := h i hi
    have := entry_lt π hi
    have := entry_lt π (show i<n by omega)
    omega

theorem exclude_down {n k q : ℕ} (π : Equiv.Perm (Fin n)) (hk : 0<k) (hkn : k<n)
    (cut : ∀ i<k,entry π i<k) (hq : 0<q) (hqn : q<n) : ¬Down π q := by
  intro hd
  have cp := up_prefix hqn.le ((compl_up π).mpr hd)
  by_cases h : k≤q
  · have hmem : 0 ∈ (range k).image (entry π) := by rw [range_image π hkn.le cut]; simp [hk]
    rcases mem_image.mp hmem with ⟨i,hi,he⟩
    have hi' := mem_range.mp hi
    have hh := cp i (by omega)
    rw [compl_entry _ (by omega),he] at hh
    omega
  · have hmem : 0 ∈ (range q).image (entry (compl π)) := by rw [range_image _ hqn.le cp]; simp [hq]
    rcases mem_image.mp hmem with ⟨i,hi,he⟩
    have hi' := mem_range.mp hi
    rw [compl_entry _ (by omega)] at he
    have := cut i (by omega)
    omega

theorem perm_to_pal {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ w : Word Bool, Pal (n+1) w ∧ ∀ p, 0<p → p<n →
      (Period (n+1) w p ↔ Up π p ∨ Down π p) := by
  by_cases h : ∃ k, 0<k ∧ k<n ∧ Up π k
  · obtain ⟨k,hk,hkn,huk⟩ := h
    obtain ⟨w,hw,he⟩ := palindrome_image (height π) (N:=n+1) (by omega) (by simpa using height_end π)
    refine ⟨w,hw,fun p hp hn => ?_⟩
    have hd := exclude_down π hk hkn (up_prefix hkn.le huk) hp hn
    rw [he,period_height π hn.le]
    tauto
  · obtain ⟨w,hw,he⟩ := palindrome_image (height (compl π)) (N:=n+1) (by omega) (by simpa using height_end (compl π))
    refine ⟨w,hw,fun p hp hn => ?_⟩
    have hu : ¬ Up π p := fun hh => h ⟨p,hp,hn,hh⟩
    rw [he,period_height _ hn.le,compl_up]
    tauto
end ClaessonProof

/- Reverse each interval between consecutive cuts and recover the cuts from the resulting permutation. -/
open OMA.S_oeis_a304178
namespace ClaessonProof

structure Block (C : ℕ → Prop) (l r : ℕ) : Prop where
  lt : l < r
  left : C l
  right : C r
  empty : ∀ j, l < j → j < r → ¬ C j

theorem block_exists (C : ℕ → Prop) (n i : ℕ) (hz : C 0) (hn : C n) (hi : i < n) :
    ∃ l r, l ≤ i ∧ i < r ∧ r ≤ n ∧ Block C l r := by
  classical
  let l := Nat.findGreatest C i
  have ex : ∃ r, i < r ∧ C r := ⟨n,hi,hn⟩
  let r := Nat.find ex
  have hr := Nat.find_spec ex
  have hl : l ≤ i := Nat.findGreatest_le i
  refine ⟨l,r,hl,hr.1,Nat.find_min' ex ⟨hi,hn⟩,?_,Nat.findGreatest_spec (Nat.zero_le i) hz,hr.2,?_⟩
  · change l< Nat.find ex
    omega
  · intro j hj hrj hc
    by_cases hji : j ≤ i
    · have h := Nat.le_findGreatest (P:=C) hji hc
      exact (not_lt_of_ge h) hj
    · exact Nat.find_min ex hrj ⟨by omega,hc⟩

theorem block_unique {C : ℕ → Prop} {l r l' r' i : ℕ}
    (a : Block C l r) (b : Block C l' r') (hl : l ≤ i) (hr : i < r)
    (hl' : l' ≤ i) (hr' : i < r') : l=l' ∧ r=r' := by
  constructor
  · rcases lt_trichotomy l l' with h|h|h
    · exact False.elim (a.empty l' h (by omega) b.left)
    · exact h
    · exact False.elim (b.empty l h (by omega) a.left)
  · rcases lt_trichotomy r r' with h|h|h
    · exact False.elim (b.empty r (by omega) h a.right)
    · exact h
    · exact False.elim (a.empty r' (by omega) h b.right)

private noncomputable def blockFlip {n : ℕ} (C : ℕ → Prop) (hz : C 0) (hn : C n) (i : Fin n) : Fin n := by
  classical
  let ex := block_exists C n i hz hn i.isLt
  let l := ex.choose
  let r := ex.choose_spec.choose
  have hs := ex.choose_spec.choose_spec
  exact ⟨l+r-1-i,by dsimp [l,r]; omega⟩

private theorem flip_eq {n : ℕ} {C : ℕ → Prop} {hz : C 0} {hn : C n}
    {l r : ℕ} (a : Block C l r) (i : Fin n) (hl : l ≤ i.val) (hr : i.val < r) :
    (blockFlip C hz hn i).val=l+r-1-i := by
  let ex := block_exists C n i hz hn i.isLt
  have hs := ex.choose_spec.choose_spec
  obtain ⟨hl',hr'⟩ := block_unique hs.2.2.2 a hs.1 hs.2.1 hl hr
  change ex.choose + ex.choose_spec.choose-1-i.val=_
  rw [hr',hl']

noncomputable def blockPerm {n : ℕ} (C : ℕ → Prop) (hz : C 0) (hn : C n) : Equiv.Perm (Fin n) := by
  let f := blockFlip C hz hn
  have inv (i : Fin n) : f (f i)=i := by
    obtain ⟨l,r,hl,hr,_,a⟩ := block_exists C n i hz hn i.isLt
    have eq : (f i).val=l+r-1-i := flip_eq a i hl hr
    apply Fin.ext
    have eq' : (f (f i)).val=l+r-1-(f i).val := flip_eq a (f i) (by omega) (by omega)
    omega
  exact ⟨f,f,inv,inv⟩

theorem block_entry {n : ℕ} {C : ℕ → Prop} {hz : C 0} {hn : C n}
    {l r i : ℕ} (a : Block C l r) (hi : i < n) (hl : l ≤ i) (hr : i < r) :
    entry (blockPerm C hz hn) i=l+r-1-i := by
  simpa [entry,hi,blockPerm] using (flip_eq (hz:=hz) (hn:=hn) a (⟨i,hi⟩ : Fin n) hl hr)

def Cut {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop := ∀ i < k,entry π i < k

theorem block_cut {n : ℕ} {C : ℕ → Prop} {hz : C 0} {hn : C n} {k : ℕ} (hk : k ≤ n) :
    Cut (blockPerm C hz hn) k ↔ C k := by
  constructor
  · intro cut
    by_contra h
    have hi : k < n := by
      by_contra! h'
      exact h ((show n=k by omega) ▸ hn)
    obtain ⟨l,r,hl,hr,hrn,a⟩ := block_exists C n k hz hn hi
    have hl' : l < k := lt_of_le_of_ne hl (fun e => h (e ▸ a.left))
    have hval := block_entry (hz:=hz) (hn:=hn) a (show l < n by omega) (le_refl l) (by omega)
    have hbad := cut l hl'
    omega
  · intro hc i hi
    obtain ⟨l,r,hl,hr,_,a⟩ := block_exists C n i hz hn (by omega)
    have rle : r ≤ k := by by_contra! h; exact a.empty k (by omega) h hc
    have hval := block_entry (hz:=hz) (hn:=hn) a (show i < n by omega) hl hr
    omega
end ClaessonProof

/- Recover the prescribed period set from a palindrome by taking its endpoint-colored letters as cuts. -/
open OMA.S_oeis_a304178
namespace ClaessonProof

theorem up_cut_shift {n p k : ℕ} {π : Equiv.Perm (Fin n)} (hp : p ≤ n) (hk : k+p ≤ n)
    (h : Up π p) : Cut π (k+p) ↔ Cut π k := by
  constructor
  · intro cut i hi
    have hval := h i (by omega)
    have hbound := cut (i+p) (by omega)
    omega
  · intro cut i hi
    by_cases hip : i < p
    · have hsmall := up_prefix hp h i hip
      omega
    · have hval := h (i-p) (by omega)
      rw [show i-p+p=i by omega] at hval
      have hbound := cut (i-p) (by omega)
      omega

private theorem up_of_mask {n p : ℕ} {C : ℕ → Prop} {hz : C 0} {hn : C n}
    (hp : p ≤ n) (hper : ∀ j, j+p ≤ n → (C (j+p) ↔ C j)) : Up (blockPerm C hz hn) p := by
  have hlast : C (n-p) := (hper _ (by omega)).mp (by simpa [Nat.sub_add_cancel hp] using hn)
  intro i hi
  obtain ⟨l,r,hl,hr,_,blk⟩ := block_exists C n i hz hn (by omega)
  have hrn : r ≤ n-p := by by_contra! h; exact blk.empty (n-p) (by omega) h hlast
  have later : Block C (l+p) (r+p) := by
    refine ⟨by omega,(hper _ (by omega)).mpr blk.left,(hper _ (by omega)).mpr blk.right,?_⟩
    intro j hj hj' hc
    apply blk.empty (j-p) (by omega) (by omega)
    apply (hper (j-p) (by omega)).mp
    simpa [Nat.sub_add_cancel (show p ≤ j by omega)] using hc
  rw [block_entry later hi (by omega) (by omega), block_entry blk (by omega) hl hr]
  omega

private def swapFirst {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0,by omega⟩ ⟨1,by omega⟩

private theorem swap_entry {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    entry (swapFirst hn) i = if i=0 then 1 else if i=1 then 0 else i := by
  simp only [entry,dif_pos hi,swapFirst,Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

private theorem swap_empty {n p : ℕ} (hn : 3 ≤ n) (hp : 0 < p) (hpn : p < n) :
    ¬(Up (swapFirst hn) p ∨ Down (swapFirst hn) p) := by
  rintro (h|h)
  · have he := h 0 (by omega)
    simp only [Nat.zero_add] at he
    rw [swap_entry hn hpn,swap_entry hn (by omega)] at he
    split_ifs at he <;> omega
  · have he := h (n-1-p) (by omega)
    rw [show n-1-p+p=n-1 by omega,swap_entry hn (by omega),swap_entry hn (by omega)] at he
    split_ifs at he <;> omega

theorem pal_to_perm {n : ℕ} (hn' : 3 ≤ n) (w : Word Bool) (pal : Pal (n+1) w) :
    ∃ π : Equiv.Perm (Fin n), ∀ p, 0 < p → p < n →
      (Period (n+1) w p ↔ Up π p ∨ Down π p) := by
  classical
  let C (j : ℕ) := w j=w 0
  have hz : C 0 := rfl
  have hn : C n := by simpa [C] using pal 0 (by omega)
  by_cases h : ∃ k, 0 < k ∧ k < n ∧ C k
  · obtain ⟨k,hk,hkn,hck⟩ := h
    let π := blockPerm C hz hn
    have cut : Cut π k := (block_cut hkn.le).mpr hck
    refine ⟨π,fun p hp hpn => ?_⟩
    constructor
    · intro per
      left
      apply up_of_mask hpn.le
      intro j hj
      exact iff_of_eq (congrArg (fun b => b=w 0) (per j (by omega)))
    · intro hor i hi
      have hu := hor.resolve_right (exclude_down π hk hkn cut hp hpn)
      have hiff : C (i+p) ↔ C i :=
        (block_cut (hz:=hz) (hn:=hn) (by omega : i+p ≤ n)).symm.trans
          ((up_cut_shift hpn.le (by omega) hu).trans (block_cut (by omega)))
      change (w (i+p)=w 0 ↔ w i=w 0) at hiff
      revert hiff
      cases w (i+p) <;> cases w i <;> cases w 0 <;> decide
  · refine ⟨swapFirst hn',fun p hp hpn => iff_of_false ?_ (swap_empty hn' hp hpn)⟩
    intro per
    have he := per 0 (by omega)
    exact h ⟨p,hp,hpn,by simpa [C] using he⟩
end ClaessonProof

/- Translate palindrome lengths to periods and recover polynomial supports from their coefficients. -/
open OMA.S_oeis_a304178 Finset Polynomial
namespace ClaessonProof

theorem pal_prefix_iff {N p : ℕ} (w : Word Bool) (hp : p≤N) (pal : Pal N w) :
    Pal (N-p) w ↔ Period N w p := by
  constructor
  · intro pref i hi
    have h := pal (i+p) hi
    have h' := pref i (by omega)
    rw [show N-1-(i+p) = N-p-1-i by omega] at h
    exact h.symm.trans h'
  · intro per i hi
    have h := pal (i+p) (by omega)
    rw [show N-1-(i+p)=N-p-1-i by omega] at h
    exact h.trans (per i (by omega))

noncomputable def encode (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Ico 1 n).filter fun p => n+1-p ∈ s

noncomputable def polynomialOf (s : Finset ℕ) : ℕ[X] := ∑ p ∈ s, X^p

theorem polynomialOf_injective : Function.Injective polynomialOf := by
  intro a b hab
  ext p
  have h := congrArg (fun f : ℕ[X] => f.coeff p) hab
  classical
  simp only [polynomialOf,finset_sum_coeff,coeff_X_pow] at h
  by_cases ha : p∈a <;> by_cases hb : p∈b <;> simp_all

theorem lengths_in_profiles {n : ℕ} (w : Word Bool) (pal : Pal (n+1) w) : lengths (n+1) w ∈ profiles (n+1) := by
  classical
  unfold profiles
  apply mem_filter.mpr
  exact ⟨mem_powerset.mpr (filter_subset _ _),w,pal,rfl⟩

theorem encoded_lengths {n : ℕ} (w : Word Bool) (π : Equiv.Perm (Fin n)) (pal : Pal (n+1) w)
    (corr : ∀ p, 0<p → p<n → (Period (n+1) w p ↔ Up π p ∨ Down π p)) :
    encode n (lengths (n+1) w)=shifts π := by
  classical
  ext p
  simp only [encode,lengths,shifts,mem_filter,mem_Ico,mem_Icc]
  by_cases hp : 0<p <;> by_cases hpn : p<n
  · have hrad := pal_prefix_iff w (show p≤n+1 by omega) pal
    rw [hrad,corr p hp hpn]
    have hi : 1≤n+1-p := by omega
    have hj : n+1-p≤n+1 := by omega
    tauto
  all_goals omega

theorem encode_injOn (n : ℕ) :
    Set.InjOn (encode n) (↑(profiles (n+1))) := by
  classical
  intro s hs t ht eq
  obtain ⟨_,w,hw,rfl⟩ := mem_filter.mp hs
  obtain ⟨_,v,hv,rfl⟩ := mem_filter.mp ht
  ext j
  simp only [lengths,mem_filter,mem_Icc]
  by_cases hj : 1≤j ∧ j≤n+1
  · simp only [hj,true_and]
    by_cases hlow : j=1
    · subst j
      constructor <;> intro _ i hi <;> have he : i=0 := by omega
      all_goals simp [he]
    by_cases hhigh : j=n+1
    · subst j
      exact ⟨fun _ => hv,fun _ => hw⟩
    have hmem : n+1-j ∈ Ico 1 n := mem_Ico.mpr ⟨by omega,by omega⟩
    have heq := Finset.ext_iff.mp eq (n+1-j)
    simpa only [encode,mem_filter,hmem,true_and,show n+1-(n+1-j)=j by omega,lengths,mem_Icc,hj] using heq
  · simp [hj]

end ClaessonProof

/- The same set of period masks indexes both finite families. -/
open OMA.S_oeis_a304178 Finset Polynomial
namespace ClaessonProof

theorem correspondence (n : ℕ) (hn : 3≤n) : (polynomials n).card=(profiles (n+1)).card := by
  classical
  let f := fun s => polynomialOf (encode n s)
  have he : polynomials n=(profiles (n+1)).image f := by
    ext poly
    constructor
    · intro hm
      obtain ⟨π,_,rfl⟩ := mem_image.mp hm
      obtain ⟨w,hpal,hcorr⟩ := perm_to_pal π
      exact mem_image.mpr ⟨lengths (n+1) w,lengths_in_profiles w hpal,
        congrArg polynomialOf (encoded_lengths w π hpal hcorr)⟩
    · intro hm
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
      obtain ⟨_,w,hpal,rfl⟩ := mem_filter.mp hs
      obtain ⟨π,hcorr⟩ := pal_to_perm hn w hpal
      exact mem_image.mpr ⟨π,mem_univ _,(congrArg polynomialOf (encoded_lengths w π hpal hcorr)).symm⟩
  rw [he]
  apply card_image_of_injOn
  intro s hs t ht eq
  exact encode_injOn n hs ht (polynomialOf_injective eq)
end ClaessonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a304178.main := by
  exact ClaessonProof.correspondence
