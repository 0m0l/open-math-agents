import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1

/-!
A 19-element set would have at least ten points on one side of the midpoint
and at least nine on the other, since neither half can hold eleven.
Encode one half by a natural number, and reject a four-term progression
using two successive intersections with shifted copies. The kernel checks
both orders of the two halves. Only coverage of the enumeration is needed.
-/

namespace Four32

def line (m d : ℕ) : ℕ :=
  let p := Nat.land m (Nat.shiftRight m d)
  Nat.land p (Nat.shiftRight p (Nat.add d d))

def clear (m : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => Nat.beq (line m (d+1)) 0 && clear m d

def masks : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, k+1 =>
    ((masks n (k+1)).map (Nat.bit false)) ++
    (((masks n k).map (Nat.bit true)).filter (fun m => clear m 5))

def cross (x y : ℕ) : Bool :=
  !(clear (Nat.lor x (Nat.shiftLeft y 16)) 10)

def compatible (x : ℕ) := (masks 16 9).all fun y => cross x y && cross y x

def Fits (S : Finset ℕ) (b m : ℕ) := ∀ i, m.testBit i = true → b+i ∈ S

variable {S : Finset ℕ} {b n k m : ℕ}
def Free (S : Finset ℕ) := ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i*d ∈ S

lemma noLine (h : Free S) (hm : Fits S b m) (d : ℕ) (hd : 0 < d) :
    line m d = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  cases hx : (line m d).testBit i with
  | false => rfl
  | true =>
    change ((m &&& (m >>> d)) &&& ((m &&& (m >>> d)) >>> (d+d))).testBit i = true at hx
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hx
    obtain ⟨⟨h0,h1⟩,h2,h3⟩ := hx
    exfalso
    refine h ⟨b+i, d, hd, ?_⟩
    intro j hj
    have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hh with rfl | rfl | rfl | rfl
    · convert hm _ h0 using 1; omega
    · convert hm _ h1 using 1; omega
    · convert hm _ h2 using 1; omega
    · convert hm _ h3 using 1; omega

lemma clear_of (h : Free S) (hm : Fits S b m) (D : ℕ) : clear m D = true := by
  induction D with
  | zero => rfl
  | succ d ih =>
    rw [clear, noLine h hm _ (by omega), ih]
    rfl

lemma prepend {v : Bool} (hm : Fits S (b+1) m) (hv : v = true → b ∈ S) :
    Fits S b (Nat.bit v m) := by
  intro i hi
  cases i with
  | zero =>
    apply hv
    cases v
    · simp [Nat.bit, Nat.testBit_zero] at hi
    · rfl
  | succ i =>
    rw [Nat.testBit_bit_succ] at hi
    rw [show b + (i+1) = b+1+i by omega]
    exact hm _ hi

lemma masks_cover (h : Free S) (T : Finset ℕ) (ht : T ⊆ S)
    (bounds : T ⊆ Finset.Ico b (b+n)) (hc : k ≤ T.card) :
    ∃ x ∈ masks n k, Fits S b x := by
  induction n generalizing T b k with
  | zero =>
    have := Finset.card_le_card bounds
    rw [Nat.card_Ico] at this
    have : k = 0 := by omega
    subst k
    exact ⟨0, by simp [masks], by simp [Fits]⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨0, by simp [masks], by simp [Fits]⟩
    | succ k =>
      have he : T.erase b ⊆ Finset.Ico (b+1) (b+1+n) := by
        intro a ha
        obtain ⟨hn,ha⟩ := Finset.mem_erase.mp ha
        have := Finset.mem_Ico.mp (bounds ha)
        apply Finset.mem_Ico.mpr
        omega
      have sub : T.erase b ⊆ S := (Finset.erase_subset _ _).trans ht
      rw [masks]
      by_cases hb : b ∈ T
      · obtain ⟨x, hx, hf⟩ := ih (k:=k) _ sub he (by rw [Finset.card_erase_of_mem hb]; omega)
        have hw := prepend (v:=true) hf (fun _ => ht hb)
        exact ⟨_, List.mem_append.mpr (.inr (List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,clear_of h hw 5⟩)),hw⟩
      · obtain ⟨x,hx,hf⟩ := ih (k:=k+1) _ sub he (by rwa [Finset.erase_eq_of_notMem hb])
        exact ⟨_, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,hx,rfl⟩)),
          prepend hf (by simp)⟩

lemma fit_halves {x y : ℕ} (hx : Fits S 1 x) (hy : Fits S 17 y) :
    Fits S 1 (x ||| (y <<< 16)) := by
  intro i hi
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hi
  rcases hi with h | ⟨h,hh⟩
  · exact hx _ h
  · rw [show 1+i = 17 + (i-16) by omega]
    exact hy _ hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_eleven : masks 16 11 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exhaustive : (masks 16 10).all compatible = true := by decide +kernel

theorem bound (hs : S ⊆ Finset.Icc 1 32) (h : Free S) : S.card ≤ 18 := by
  let L := S.filter (fun i => i ≤ 16)
  let R := S.filter (fun i => ¬ i ≤ 16)
  have total : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
  have l (k) (hk : k ≤ L.card) := masks_cover (n:=16) (b:=1) h L (Finset.filter_subset _ _)
    (by intro i hi; obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
        have := Finset.mem_Icc.mp (hs ha); apply Finset.mem_Ico.mpr; omega) hk
  have r (k) (hk : k ≤ R.card) := masks_cover (n:=16) (b:=17) h R (Finset.filter_subset _ _)
    (by intro i hi; obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
        have := Finset.mem_Icc.mp (hs ha); apply Finset.mem_Ico.mpr; omega) hk
  have hl : L.card < 11 := by
    by_contra! hh
    obtain ⟨x,hx,_⟩ := l 11 hh
    simp [no_eleven] at hx
  have hr : R.card < 11 := by
    by_contra! hh
    obtain ⟨x,hx,_⟩ := r 11 hh
    simp [no_eleven] at hx
  have conflict (x y) (hx : x ∈ masks 16 10) (hy : y ∈ masks 16 9) :
      cross x y = true ∧ cross y x = true :=
    by
      have cc := List.all_eq_true.mp exhaustive x hx
      unfold compatible at cc
      exact (Bool.and_eq_true _ _).mp (List.all_eq_true.mp cc y hy)
  by_contra! bad
  by_cases hb : 10 ≤ L.card
  · obtain ⟨x,hx,fx⟩ := l 10 hb
    obtain ⟨y,hy,fy⟩ := r 9 (by omega)
    have hc := (conflict x y hx hy).1
    change (!clear (x ||| (y <<< 16)) 10) = true at hc
    rw [clear_of h (fit_halves fx fy)] at hc
    exact Bool.noConfusion hc
  · obtain ⟨x,hx,fx⟩ := l 9 (by omega)
    obtain ⟨y,hy,fy⟩ := r 10 (by omega)
    have hc := (conflict y x hy hx).2
    change (!clear (x ||| (y <<< 16)) 10) = true at hc
    rw [clear_of h (fit_halves fx fy)] at hc
    exact Bool.noConfusion hc

end Four32

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1.H1 := by
  intro S hs hf
  exact Four32.bound hs ((OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1.apFree_iff (by decide : 1 < 4)).mp hf)
