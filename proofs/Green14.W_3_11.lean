import FormalConjectures.GreensOpenProblems.«14»
import Mathlib
section
open Set Green14
open scoped Classical
namespace OMA.R_Green14_W_3_11_R1
def H1 : Prop :=
  ∀ r : Fin 114 → Bool, ∀ j : Fin 6, 0 ≤ j.val → j.val ≤ 1 →
    r (Fin.ofNat 114 (56 - j.val)) = true →
    (∀ i : Fin 114, 56 - j.val < i.val → i.val < 57 + j.val → r i = false) →
    ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧ a.val + (if b then 2 else 10) * d.val < 114 ∧
      ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) → r (Fin.ofNat 114 (a.val + t.val * d.val)) = b
def H2 : Prop :=
  ∀ r : Fin 114 → Bool, ∀ j : Fin 6, 2 ≤ j.val → j.val ≤ 3 →
    r (Fin.ofNat 114 (56 - j.val)) = true →
    (∀ i : Fin 114, 56 - j.val < i.val → i.val < 57 + j.val → r i = false) →
    ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧ a.val + (if b then 2 else 10) * d.val < 114 ∧
      ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) → r (Fin.ofNat 114 (a.val + t.val * d.val)) = b
def H3 : Prop :=
  ∀ r : Fin 114 → Bool, ∀ j : Fin 6, 4 ≤ j.val → j.val ≤ 5 →
    r (Fin.ofNat 114 (56 - j.val)) = true →
    (∀ i : Fin 114, 56 - j.val < i.val → i.val < 57 + j.val → r i = false) →
    ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧ a.val + (if b then 2 else 10) * d.val < 114 ∧
      ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) → r (Fin.ofNat 114 (a.val + t.val * d.val)) = b
theorem mixedMonoAPGuaranteeSet_upward (k r : ℕ) {M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ mixedMonoAPGuaranteeSet k r) :
    N ∈ mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let emb : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x ↦ ⟨x, x.2.1, x.2.2.trans hMN⟩, by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : Icc 1 N ↦ (z : Nat)) h⟩
  let restricted : Icc 1 M → Fin 2 := fun x ↦ coloring (emb x)
  rcases hM restricted with hzero | hone
  · left
    rcases hzero with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
  · right
    rcases hone with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
private theorem W_ge_succ_of_not_mem (k r N : ℕ)
    (hne : (mixedMonoAPGuaranteeSet k r).Nonempty) (hbad : N ∉ mixedMonoAPGuaranteeSet k r) :
    N + 1 ≤ W k r := by
  rw [W]
  apply le_csInf hne
  intro b hb
  by_contra hle
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  exact hbad (mixedMonoAPGuaranteeSet_upward k r hbN hb)
private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a+i.val*d < N)
    (mono : ∀ (i : Fin k) (hi : a+i.val*d < N), c ⟨a+i.val*d+1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val*d + 1
  have inj : Function.Injective value := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa [value] using h)
  let point : Fin k ↪ Icc 1 N := ⟨fun i => ⟨value i, by
    have := bound i
    dsimp [value]
    constructor <;> omega⟩, fun i j h => inj (congrArg Subtype.val h)⟩
  let s := Finset.univ.map point
  have eqs : ({(z : Nat) | z ∈ s} : Set Nat) = range value := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨point i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)
private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val-1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k-1)*d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val*d.val) = col := by
  obtain ⟨s,⟨a,d,hcard,hset⟩,hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i*d := by
    change a + i*d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k-1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k-1)*d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k-1)*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
  refine ⟨⟨a-1,by omega⟩,⟨d,by omega⟩,hpos,by change a-1+(k-1)*d < N; omega,?_⟩
  intro i
  obtain ⟨x,hx,hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val*d) = col
  convert he using 2 <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem lower_witness : 113 ∉ mixedMonoAPGuaranteeSet 3 11 := by
  let q (i : ℕ) : Fin 2 := if (0x20218100260081401b0020600400 : ℕ).testBit i then 0 else 1
  have red : ∀ a d : Fin 113, 0 < d.val → a.val + 2*d.val < 113 →
      ¬ ∀ i : Fin 3, q (a.val + i.val*d.val) = 0 := by decide +kernel
  have blue : ∀ a d : Fin 113, 0 < d.val → a.val + 10*d.val < 113 →
      ¬ ∀ i : Fin 11, q (a.val + i.val*d.val) = 1 := by decide +kernel
  intro h
  rcases h (fun x => q (x.val-1)) with hr | hb
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    exact red a d hd hbound hc
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 11) q 1 hb
    exact blue a d hd hbound hc
private lemma idx_val (i : ℕ) (hi : i < 114) : (Fin.ofNat 114 i).val = i :=
  Nat.mod_eq_of_lt hi
private lemma some_progression (h₁ : H1) (h₂ : H2) (h₃ : H3) (r : Fin 114 → Bool) :
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 10)*d < 114 ∧
      ∀ t ≤ (if b then 2 else 10), r (Fin.ofNat 114 (a+t*d)) = b := by
  let Good (s : Fin 114 → Bool) := ∃ (b : Bool) (a d : ℕ),
    0 < d ∧ a + (if b then 2 else 10)*d < 114 ∧
      ∀ t ≤ (if b then 2 else 10), s (Fin.ofNat 114 (a+t*d)) = b
  have normal (s : Fin 114 → Bool) (j : ℕ) (hj : j ≤ 5)
      (hr : s (Fin.ofNat 114 (56-j)) = true)
      (hb : ∀ i : Fin 114, 56-j < i.val → i.val < 57+j → s i = false) : Good s := by
    let k : Fin 6 := ⟨j,by omega⟩
    have hc : ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧
        a.val + (if b then 2 else 10)*d.val < 114 ∧
        ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) →
          s (Fin.ofNat 114 (a.val+t.val*d.val)) = b := by
      by_cases h : j ≤ 1
      · exact h₁ s k (Nat.zero_le j) h hr hb
      by_cases h' : j ≤ 3
      · exact h₂ s k (show 2 ≤ j by omega) h' hr hb
      exact h₃ s k (show 4 ≤ j by omega) hj hr hb
    obtain ⟨b,a,d,hd,he,hm⟩ := hc
    refine ⟨b,a.val,d.val,hd,he,?_⟩
    intro t ht
    have hL : (if b then 2 else 10 : ℕ) ≤ 10 := by cases b <;> decide
    exact hm ⟨t,by omega⟩ ht
  let P (j : ℕ) := j ≤ 5 ∧
    (r (Fin.ofNat 114 (56-j)) = true ∨ r (Fin.ofNat 114 (57+j)) = true)
  by_cases h : ∃ j, P j
  · let j := Nat.find h
    obtain ⟨hj, hred⟩ := Nat.find_spec h
    change j ≤ 5 at hj
    have blue (i : ℕ) (hi : 56-j < i) (hi' : i < 57+j) :
        r (Fin.ofNat 114 i) = false := by
      by_contra! hh
      by_cases left : i ≤ 56
      · have heq : 56 - (56-i) = i := by omega
        have hp : P (56-i) := ⟨by omega,Or.inl (by simpa [heq] using hh)⟩
        have := Nat.find_min' h hp
        change j ≤ 56-i at this
        omega
      · have heq : 57 + (i-57) = i := by omega
        have hp : P (i-57) := ⟨by omega,Or.inr (by simpa [heq] using hh)⟩
        have := Nat.find_min' h hp
        change j ≤ i-57 at this
        omega
    rcases hred with left | right
    · apply normal r j hj left
      intro i hi hi'
      simpa using blue i.val hi hi'
    · let flip (i : Fin 114) := r (Fin.ofNat 114 (113-i.val))
      have hf : flip (Fin.ofNat 114 (56-j)) = true := by
        dsimp only [flip]
        rw [idx_val _ (by omega), show 113-(56-j) = 57+j by omega]
        exact right
      have hb (i : Fin 114) (hl : 56-j < i.val) (hr : i.val < 57+j) : flip i = false :=
        blue _ (by omega) (by omega)
      obtain ⟨b,a,d,hd,he,hm⟩ := normal flip j hj hf hb
      let L : ℕ := if b then 2 else 10
      change a + L*d < 114 at he
      change ∀ t ≤ L, flip (Fin.ofNat 114 (a+t*d)) = b at hm
      refine ⟨b,113-(a+L*d),d,hd,by change 113-(a+L*d)+L*d < 114; omega,?_⟩
      intro t ht
      change t ≤ L at ht
      have hh := hm (L-t) (by omega)
      dsimp only [flip] at hh
      have hmul := Nat.mul_le_mul_right d ht
      rw [Nat.sub_mul,idx_val _ (by omega)] at hh
      simpa only [show 113-(a+(L*d-t*d)) = 113-(a+L*d)+t*d by omega] using hh
  · refine ⟨false,51,1,by decide,by decide,?_⟩
    intro t ht
    change t ≤ 10 at ht
    by_contra! hh
    have hh : r (Fin.ofNat 114 (51+t*1)) = true := by simpa using hh
    by_cases left : t ≤ 5
    · have heq : 56-(5-t) = 51+t*1 := by omega
      exact h ⟨5-t,by omega,Or.inl (by simpa only [heq] using hh)⟩
    · have heq : 57+(t-6) = 51+t*1 := by omega
      exact h ⟨t-6,by omega,Or.inr (by simpa only [heq] using hh)⟩
theorem main : H1 → H2 → H3 → type_of% @Green14.W_3_11 := by
  intro h₁ h₂ h₃
  have upper : 114 ∈ mixedMonoAPGuaranteeSet 3 11 := by
    intro c
    let r (i : Fin 114) := decide (c ⟨i.val+1, by constructor <;> omega⟩ = 0)
    obtain ⟨b,a,d,hd,he,hm⟩ := some_progression h₁ h₂ h₃ r
    cases b
    · right
      apply progression_at (a := a) hd c 1
      · intro i
        have := Nat.mul_le_mul_right d (show i.val ≤ 10 by omega)
        simp only [Bool.false_eq_true,if_false] at he
        omega
      · intro i hi
        have hh := hm i.val (by change i.val ≤ 10; omega)
        have hx : Fin.ofNat 114 (a+i.val*d) = ⟨a+i.val*d,hi⟩ := Fin.ext (idx_val _ hi)
        rw [hx] at hh
        dsimp only [r] at hh
        have hv : c ⟨a+i.val*d+1,by constructor <;> omega⟩ ≠ 0 := of_decide_eq_false hh
        exact (show ∀ x : Fin 2, x ≠ 0 → x = 1 by decide) _ hv
    · left
      apply progression_at (a := a) hd c 0
      · intro i
        have := Nat.mul_le_mul_right d (show i.val ≤ 2 by omega)
        simp only [if_true] at he
        omega
      · intro i hi
        have hh := hm i.val (by change i.val ≤ 2; omega)
        have hx : Fin.ofNat 114 (a+i.val*d) = ⟨a+i.val*d,hi⟩ := Fin.ext (idx_val _ hi)
        rw [hx] at hh
        dsimp only [r] at hh
        exact of_decide_eq_true hh
  exact le_antisymm (Nat.sInf_le upper)
    (W_ge_succ_of_not_mem 3 11 113 ⟨114,upper⟩ lower_witness)
end OMA.R_Green14_W_3_11_R1
end
section
namespace OMA.Gap1
private def NoTriple (R : Nat → Prop) :=
  ∀ a d, 0 < d → R a → R (a+d) → R (a+2*d) → False
private lemma distinct_terms {R : Nat → Prop} (hn : NoTriple R) {u v w : Nat}
    (hu : R u) (hv : R v) (hw : R w) (he : u+w=2*v) (hne : u ≠ w) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact hn u (v-u) (by omega) hu (by simpa only [show u+(v-u)=v by omega] using hv)
      (by simpa only [show u+2*(v-u)=w by omega] using hw)
  · exact hn w (v-w) (by omega) hw (by simpa only [show w+(v-w)=v by omega] using hv)
      (by simpa only [show w+2*(v-w)=u by omega] using hu)
private structure Marks where
  rev : Nat
  dbl : Nat
  ev : Nat
  od : Nat
private def mark (q : Nat) : Marks :=
  ⟨1 <<< (7*(112-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0,
    if q%2=1 then 1 <<< (7*(q/2)) else 0⟩
private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩
private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (14*p)) >>> 784) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2)))
private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false
private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 112) : Good R (mark q) := by
  intro p t hp ht hne
  have h₁ : t+q ≠ 2*p := fun he =>
    distinct_terms hn ht hp hq he (by rintro rfl; omega)
  have h₂ : t+p ≠ 2*q := fun he => distinct_terms hn ht hq hp he hne
  have h₃ : p+q ≠ 2*t := fun he =>
    distinct_terms hn hp ht hq he (by rintro rfl; omega)
  have single (x i : Nat) : (1 <<< x : Nat).testBit i = decide (x=i) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  unfold forbidden mark
  split_ifs <;> simp only [Nat.testBit_or, Nat.testBit_shiftRight, single,
    Nat.testBit_shiftLeft, Nat.zero_testBit, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> intros <;> first | trivial | omega
private lemma join_good {R : Nat → Prop} {s u : Marks} (hs : Good R s) (hu : Good R u) :
    Good R (join s u) := by
  intro p t hp ht hn
  have h₁ := hs p t hp ht hn
  have h₂ := hu p t hp ht hn
  unfold forbidden at *
  unfold join
  split_ifs at * <;> simp_all [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
private def addRed (s : Marks) (a p : Nat) : Marks × Nat :=
  let bad := forbidden s p
  (join s (mark p), (a ^^^ (a &&& bad)) ||| (1 <<< (7*p)))
private def Bad (hit : (Nat → Prop) → Prop) (seed : Marks × Nat) :=
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 112) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False
private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]
private def convolution : Nat := 0x10000000000000000000800000000000000000040000000000000000002000000000000000000100000000000000000008000000000000000000400000000000000000020000000000000000001000000000000000000080000000000000000004000000000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000000000000000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000000000000000000000000000000000000000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000000000000000000000000000000000000000000000000000000000000000010000000000008000000000004000000000002000000000001000000000000800000000000400000000000200000000000100000000000080000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000200000020000002000000200000020000002000000200000020000002000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000080000400002000010000080000400002000010000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020008002000800200080020008002000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081
private def base (d : Nat) : Nat :=
  (convolution >>> (791 * (d-1))) % (1 <<< 791)
private def pattern (i : Nat) : Nat :=
  let d := i%11+1
  (base d) <<< (7*((i/11)%(113-10*d)))
private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t
private def pointIndex (x : Nat) : Nat :=
  ((0x33414c72d017803435dd7ab1735523c3d6400493ee673150011808abd72260787c62db40598092e0000509290e31903c53d580754a6207c2a509960308b2201fec1c862009b23553aad1d9bca00c37595c2d0be031efe011b6467a400d018043da2a8106276ec153ab40277002119bb9c025 : Nat) >>> (7*((x ^^^ (x-1))%131))) % 128
private def slotIndex (x : Nat) : Nat :=
  ((0x13365000000000000002448009f4aa9a0000004ec0001e0351aef78550000006740024800084870800000c140037b440000bd00002a000003e9000000000000000002a0000000000000300000052c20000000001c800000026958000000660171905ac0000000000000000000428ed33a25800000043000b00001797928d0000004360000000065e4609000044e000000d10000010e2ce00000120000000000001f0000b8400000000000000003b80c400000000234279616a029c000000ac0000000027028000000044001302ef07c5088b10200052c140ff0000fc3b10f3b2000000612c4454000b536200000000000000000000000008c8001a8000000004d64b4c2150000820000002b2000000003d315c000550b29f89f95c13400000123136018ea0000009dc001511180000007d00000000037648c64000395b2530000002764956b000000000000000008f0cc0000000000000016ebb0f7800518dc08214f1e4b04dd8000000000a0001922580000031e000000041a600139800000a2cbdb0400e00000000000f7c2915a08c7d00000000079400000000000e237d0001dd2504b17d10400000142200003675f40d1ea1dd620000bc0001da0000010e000198000000000012a0970001280012b000fd05c000000add080001c8c8c000001de001f50000008c460000000000000000903d4000091240006a9f34a432c000001e800000000000000001d34c2000000b30006b8e38000002fc4e96089816c000002b6000000002ec000000000006cd4c0743b6001b88000007a0120fd5f1188c7000000d14000000fc000000000001b903940000000388000000009725e0920011f9fc0006c80000045400006000206000001360000000000077c2046c80000000171000000000000000008a00000065c0342e8000886c0de0dd0005c4000cd0008f47baf90d28cc0002f64a0000000000000000124604000000000000000000000000074027112000000000008140000000070c00000000b0c000005dc0000f23e0001f0000001cec6c002cc18e000000083244dd401a8000630002a225e00000000372000003460000005311e29a0000000070c000003915140000000000000000000000a59a20000004687523246c0000000000006c000f9000000df023000000b28005c8000000004960000712a428904d30000e600135108000000c80003fa000d380000000000000344000e48ad5ae00000000000000700c60000006111f4260002d2ae00074540a5600065c000000f6001e98000000015c1c611418000143000000000004ea001a880061a000de9453a47c40000033400008ad824224000000456000848000003cc00141000598003ff0006181288800079000000000000003870000a80000000000151800000a7c2880a2ae000001870010280021e40c0009102900000042b03304000001cf000000670df00000000058000000170001a4000be00000038cff0001580017b800000000b6000000254000003700000003a000000b780000060c0000035e190dd0ab82a001ae253226b34000000000000008f000ecc000000000000000021ac39131a5000000350000000c800000000000ce0c3000c3c0000000000000000228000003bd000854e703b5da2f03f9a41f4000ff8000001d4000000000000000013c0009a249000ce40d00000000080b880580000000000000000163000000000e90007c800021000aad2e800116140fd000000115ad8000001ac23819000ab400330000014000000000019d800000a243780000013800000000000000000000000000000000800294000000000000006340000030a0007b39c000250000002aa0005d80000004800000000000000dc0000000000054200000436000000f33a8000000000000000000000000064458065000000390000000600019973a001d380000091d8d0002ee001c900010c270000b40000006c2a00000006b01d000d98003c82c8000592aa000000201350004e8420000004e45e9de0003e000000000528e28004520018c21d000000588000000011a8001940012f87a01e000000002ac0000001c0000000b295000000000003a000038000000000000000001b0318000000000000069e30400000002000000007ea0000016e28c000000ee0000c215800000000000870bc1a00000000014c0008256c68c0000000079c0000000042cb828d026000000000f2000000006e40014b8000000000005c0005387121f4fe000000000009a55aa6c5580000801f41459c5b02d422b2c000ec33645c94867000d6800144150000510001bc2a541000066000002e30406b4000004e800000000000604002c2000000860420005b4000001fc17c7580b0000e000000000001be3b2000000000002600f4002093f624c00000 : Nat) >>> (11*((x ^^^ (x-1))%1259))) % 2048
private def slots : Nat := 0x40810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000
private def high : Nat := slots <<< 6
private def fieldMask : Nat := slots * 127
private def erase (a p : Nat) := a ^^^ (a &&& (1 <<< (7*p)))
private lemma erase_safe {R : Nat → Prop} {a p : Nat}
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : ¬R p) :
    ∀ x, R x → (erase a p).testBit (7*x) = true := by
  intro t ht
  have hne : p ≠ t := fun he => hp (he ▸ ht)
  simp [erase, Nat.testBit_xor, ha t ht, Nat.shiftLeft_eq, hne]
private def suggest (a red : Nat) : Nat :=
  let sums := Nat.land (Nat.mul (a + 5 * red) convolution) fieldMask
  let z := Nat.land (Nat.sub high sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 1 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 2 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 3 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 4 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 5 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else 1243
private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| (1 <<< (7*p)))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1
private def choose (s : State) (slot rest : Nat) : Nat :=
  if slot < 1243 then pointIndex rest else
    let free := s.1.2 ^^^ s.2
    let back := free &&& 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    pointIndex (if back = 0 then free else back)
private def visit : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    if rest = 0 then true else
      let p := choose s slot rest
      visit fuel (leftStep s p) &&
        (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))
private theorem visit_sound (fuel : Nat) (s : State) (hw : visit fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero => simp [visit] at hw
  | succ fuel ih =>
    intro R bound hn hit hs ha
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    let p := choose s slot rest
    obtain ⟨t,hbit,ht⟩ := hit slot
    have hr : rest.testBit (7*t) = true := by simp [rest, hbit, ha t ht]
    have nonempty : rest ≠ 0 := by intro h; simp [h] at hr
    change (if rest = 0 then true else visit fuel (leftStep s p) &&
      (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))) = true at hw
    rw [if_neg nonempty, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
    by_cases hp : R p
    · exact ih _ hw.1 R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
    · rcases hw.2 with hsingle | hright
      · rw [hsingle, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hr
        exact hp ((show t = p by have := of_decide_eq_true hr; omega) ▸ ht)
      · exact ih _ hright R bound hn hit hs (erase_safe ha hp)
private def available : Nat := 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081
private def initial : State := ((mark 55, available), 1 <<< (7*55))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
private theorem complete : Closed initial :=
  visit_sound 52 initial (by decide +kernel)
private def Mono (r : Fin 114 → Bool) := ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧
  a.val + (if b then 2 else 10) * d.val < 114 ∧
  ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) →
    r (Fin.ofNat 114 (a.val+t.val*d.val)) = b
private def Red (r : Fin 114 → Bool) (o x : Nat) :=
  x < 113 ∧ r (Fin.ofNat 114 (o+x)) = true
private lemma triple_free {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1)
    (hn : ¬ Mono r) : NoTriple (Red r o) := by
  intro a d hd h₀ h₁ h₂
  obtain ⟨hb,hc⟩ := h₂
  apply hn
  refine ⟨true, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+2*d<114; omega, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  rcases (show t.val=0 ∨ t.val=1 ∨ t.val=2 by omega) with he|he|he
  · simpa [he] using h₀.2
  · simpa [he, Nat.add_assoc] using h₁.2
  · simpa [he, Nat.add_assoc] using hc
private lemma base_bit : ∀ d : Fin 12, 0 < d.val → ∀ t : Fin 11,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel
private lemma hit_at {r : Fin 114 → Bool} {o a d : Nat} (ho : o ≤ 1) (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+10*d < 113) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r o t := by
  by_contra! bad
  apply hn
  refine ⟨false, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+10*d<114; omega, ?_⟩
  intro t _
  have ht := Nat.mul_le_mul_right d (show t.val ≤ 10 by omega)
  have hm : ((base d) <<< (7*a)).testBit (7*(a+t.val*d)) = true := by
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using base_bit ⟨d,by omega⟩ hd t
  apply Bool.eq_false_iff.mpr
  intro hred
  exact bad _ hm ⟨by omega, by simpa [Nat.add_assoc] using hred⟩
private lemma hit_all {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1) (hn : ¬ Mono r) :
    Hits (Red r o) := by
  intro i
  dsimp only [pattern]
  have hd := Nat.mod_lt i (show 0 < 11 by omega)
  have ha := Nat.mod_lt (i/11) (show 0 < 113-10*(i%11+1) by omega)
  apply hit_at ho hn <;> omega
private lemma from_center {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1)
    (hr : r (Fin.ofNat 114 (o+55)) = true)
    (gap : ∀ x : Nat, 55 < x → x ≤ 55 → r (Fin.ofNat 114 (o+x)) = false) : Mono r := by
  by_contra hn
  have hred : Red r o 55 := ⟨by decide, hr⟩
  have hb : ∀ x, Red r o x → x ≤ 112 := fun _ hx => Nat.le_of_lt_succ hx.1
  refine complete (Red r o) hb (triple_free ho hn) (hit_all ho hn) ?_ ?_
  · exact mark_good (triple_free ho hn) hred (by decide)
  · intro x hx
    have h : ∀ i : Fin 113, (i.val ≤ 55 ∨ 55 < i.val) →
        available.testBit (7*i.val) = true := by decide +kernel
    refine h ⟨x,hx.1⟩ ?_
    change x ≤ 55 ∨ 55 < x
    by_contra! inside
    have hfalse := gap x inside.1 inside.2
    exact Bool.noConfusion (hfalse.symm.trans hx.2)
end OMA.Gap1
theorem sub_H1 : OMA.R_Green14_W_3_11_R1.H1 := by
  intro r j hl hu hr gap
  let o := 1 - j.val
  apply OMA.Gap1.from_center (r:=r) (o:=o) (by unfold o; omega)
  · rw [show o+55 = 56-j.val by unfold o; omega]
    exact hr
  · intro x h₁ h₂
    have bound : o+x < 114 := by unfold o; omega
    have he : (Fin.ofNat 114 (o+x)).val = o+x := Nat.mod_eq_of_lt bound
    exact gap (Fin.ofNat 114 (o+x)) (by rw [he]; unfold o; omega)
      (by rw [he]; unfold o; omega)
end
section
namespace OMA.Gap2
private def NoTriple (R : Nat → Prop) :=
  ∀ a d, 0 < d → R a → R (a+d) → R (a+2*d) → False
private lemma distinct_terms {R : Nat → Prop} (hn : NoTriple R) {u v w : Nat}
    (hu : R u) (hv : R v) (hw : R w) (he : u+w=2*v) (hne : u ≠ w) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact hn u (v-u) (by omega) hu (by simpa only [show u+(v-u)=v by omega] using hv)
      (by simpa only [show u+2*(v-u)=w by omega] using hw)
  · exact hn w (v-w) (by omega) hw (by simpa only [show w+(v-w)=v by omega] using hv)
      (by simpa only [show w+2*(v-w)=u by omega] using hu)
private structure Marks where
  rev : Nat
  dbl : Nat
  ev : Nat
  od : Nat
private def mark (q : Nat) : Marks :=
  ⟨1 <<< (7*(112-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0,
    if q%2=1 then 1 <<< (7*(q/2)) else 0⟩
private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩
private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (14*p)) >>> 784) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2)))
private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false
private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 112) : Good R (mark q) := by
  intro p t hp ht hne
  have h₁ : t+q ≠ 2*p := fun he =>
    distinct_terms hn ht hp hq he (by rintro rfl; omega)
  have h₂ : t+p ≠ 2*q := fun he => distinct_terms hn ht hq hp he hne
  have h₃ : p+q ≠ 2*t := fun he =>
    distinct_terms hn hp ht hq he (by rintro rfl; omega)
  have single (x i : Nat) : (1 <<< x : Nat).testBit i = decide (x=i) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  unfold forbidden mark
  split_ifs <;> simp only [Nat.testBit_or, Nat.testBit_shiftRight, single,
    Nat.testBit_shiftLeft, Nat.zero_testBit, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> intros <;> first | trivial | omega
private lemma join_good {R : Nat → Prop} {s u : Marks} (hs : Good R s) (hu : Good R u) :
    Good R (join s u) := by
  intro p t hp ht hn
  have h₁ := hs p t hp ht hn
  have h₂ := hu p t hp ht hn
  unfold forbidden at *
  unfold join
  split_ifs at * <;> simp_all [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
private def addRed (s : Marks) (a p : Nat) : Marks × Nat :=
  let bad := forbidden s p
  (join s (mark p), (a ^^^ (a &&& bad)) ||| (1 <<< (7*p)))
private def Bad (hit : (Nat → Prop) → Prop) (seed : Marks × Nat) :=
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 112) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False
private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]
private def convolution : Nat := 0x10000000000000000000800000000000000000040000000000000000002000000000000000000100000000000000000008000000000000000000400000000000000000020000000000000000001000000000000000000080000000000000000004000000000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000000000000000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000000000000000000000000000000000000000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000000000000000000000000000000000000000000000000000000000000000010000000000008000000000004000000000002000000000001000000000000800000000000400000000000200000000000100000000000080000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000200000020000002000000200000020000002000000200000020000002000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000080000400002000010000080000400002000010000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020008002000800200080020008002000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081
private def base (d : Nat) : Nat :=
  (convolution >>> (791 * (d-1))) % (1 <<< 791)
private def pattern (i : Nat) : Nat :=
  let d := i%11+1
  (base d) <<< (7*((i/11)%(113-10*d)))
private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t
private def pointIndex (x : Nat) : Nat :=
  ((0x33414c72d017803435dd7ab1735523c3d6400493ee673150011808abd72260787c62db40598092e0000509290e31903c53d580754a6207c2a509960308b2201fec1c862009b23553aad1d9bca00c37595c2d0be031efe011b6467a400d018043da2a8106276ec153ab40277002119bb9c025 : Nat) >>> (7*((x ^^^ (x-1))%131))) % 128
private def slotIndex (x : Nat) : Nat :=
  ((0x13365000000000000002448009f4aa9a0000004ec0001e0351aef78550000006740024800084870800000c140037b440000bd00002a000003e9000000000000000002a0000000000000300000052c20000000001c800000026958000000660171905ac0000000000000000000428ed33a25800000043000b00001797928d0000004360000000065e4609000044e000000d10000010e2ce00000120000000000001f0000b8400000000000000003b80c400000000234279616a029c000000ac0000000027028000000044001302ef07c5088b10200052c140ff0000fc3b10f3b2000000612c4454000b536200000000000000000000000008c8001a8000000004d64b4c2150000820000002b2000000003d315c000550b29f89f95c13400000123136018ea0000009dc001511180000007d00000000037648c64000395b2530000002764956b000000000000000008f0cc0000000000000016ebb0f7800518dc08214f1e4b04dd8000000000a0001922580000031e000000041a600139800000a2cbdb0400e00000000000f7c2915a08c7d00000000079400000000000e237d0001dd2504b17d10400000142200003675f40d1ea1dd620000bc0001da0000010e000198000000000012a0970001280012b000fd05c000000add080001c8c8c000001de001f50000008c460000000000000000903d4000091240006a9f34a432c000001e800000000000000001d34c2000000b30006b8e38000002fc4e96089816c000002b6000000002ec000000000006cd4c0743b6001b88000007a0120fd5f1188c7000000d14000000fc000000000001b903940000000388000000009725e0920011f9fc0006c80000045400006000206000001360000000000077c2046c80000000171000000000000000008a00000065c0342e8000886c0de0dd0005c4000cd0008f47baf90d28cc0002f64a0000000000000000124604000000000000000000000000074027112000000000008140000000070c00000000b0c000005dc0000f23e0001f0000001cec6c002cc18e000000083244dd401a8000630002a225e00000000372000003460000005311e29a0000000070c000003915140000000000000000000000a59a20000004687523246c0000000000006c000f9000000df023000000b28005c8000000004960000712a428904d30000e600135108000000c80003fa000d380000000000000344000e48ad5ae00000000000000700c60000006111f4260002d2ae00074540a5600065c000000f6001e98000000015c1c611418000143000000000004ea001a880061a000de9453a47c40000033400008ad824224000000456000848000003cc00141000598003ff0006181288800079000000000000003870000a80000000000151800000a7c2880a2ae000001870010280021e40c0009102900000042b03304000001cf000000670df00000000058000000170001a4000be00000038cff0001580017b800000000b6000000254000003700000003a000000b780000060c0000035e190dd0ab82a001ae253226b34000000000000008f000ecc000000000000000021ac39131a5000000350000000c800000000000ce0c3000c3c0000000000000000228000003bd000854e703b5da2f03f9a41f4000ff8000001d4000000000000000013c0009a249000ce40d00000000080b880580000000000000000163000000000e90007c800021000aad2e800116140fd000000115ad8000001ac23819000ab400330000014000000000019d800000a243780000013800000000000000000000000000000000800294000000000000006340000030a0007b39c000250000002aa0005d80000004800000000000000dc0000000000054200000436000000f33a8000000000000000000000000064458065000000390000000600019973a001d380000091d8d0002ee001c900010c270000b40000006c2a00000006b01d000d98003c82c8000592aa000000201350004e8420000004e45e9de0003e000000000528e28004520018c21d000000588000000011a8001940012f87a01e000000002ac0000001c0000000b295000000000003a000038000000000000000001b0318000000000000069e30400000002000000007ea0000016e28c000000ee0000c215800000000000870bc1a00000000014c0008256c68c0000000079c0000000042cb828d026000000000f2000000006e40014b8000000000005c0005387121f4fe000000000009a55aa6c5580000801f41459c5b02d422b2c000ec33645c94867000d6800144150000510001bc2a541000066000002e30406b4000004e800000000000604002c2000000860420005b4000001fc17c7580b0000e000000000001be3b2000000000002600f4002093f624c00000 : Nat) >>> (11*((x ^^^ (x-1))%1259))) % 2048
private def slots : Nat := 0x40810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000
private def high : Nat := slots <<< 6
private def fieldMask : Nat := slots * 127
private def erase (a p : Nat) := a ^^^ (a &&& (1 <<< (7*p)))
private lemma erase_safe {R : Nat → Prop} {a p : Nat}
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : ¬R p) :
    ∀ x, R x → (erase a p).testBit (7*x) = true := by
  intro t ht
  have hne : p ≠ t := fun he => hp (he ▸ ht)
  simp [erase, Nat.testBit_xor, ha t ht, Nat.shiftLeft_eq, hne]
private def suggest (a red : Nat) : Nat :=
  let sums := Nat.land (Nat.mul (a + 5 * red) convolution) fieldMask
  let z := Nat.land (Nat.sub high sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 1 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 2 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 3 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 4 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 5 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else 1243
private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| (1 <<< (7*p)))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1
private def choose (s : State) (slot rest : Nat) : Nat :=
  if slot < 1243 then pointIndex rest else
    let free := s.1.2 ^^^ s.2
    let back := free &&& 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    pointIndex (if back = 0 then free else back)
private def visit : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    if rest = 0 then true else
      let p := choose s slot rest
      visit fuel (leftStep s p) &&
        (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))
private theorem visit_sound (fuel : Nat) (s : State) (hw : visit fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero => simp [visit] at hw
  | succ fuel ih =>
    intro R bound hn hit hs ha
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    let p := choose s slot rest
    obtain ⟨t,hbit,ht⟩ := hit slot
    have hr : rest.testBit (7*t) = true := by simp [rest, hbit, ha t ht]
    have nonempty : rest ≠ 0 := by intro h; simp [h] at hr
    change (if rest = 0 then true else visit fuel (leftStep s p) &&
      (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))) = true at hw
    rw [if_neg nonempty, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
    by_cases hp : R p
    · exact ih _ hw.1 R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
    · rcases hw.2 with hsingle | hright
      · rw [hsingle, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hr
        exact hp ((show t = p by have := of_decide_eq_true hr; omega) ▸ ht)
      · exact ih _ hright R bound hn hit hs (erase_safe ha hp)
private def available : Nat := 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081
private def initial : State := ((mark 53, available), 1 <<< (7*53))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
private theorem complete : Closed initial :=
  visit_sound 52 initial (by decide +kernel)
private def Mono (r : Fin 114 → Bool) := ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧
  a.val + (if b then 2 else 10) * d.val < 114 ∧
  ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) →
    r (Fin.ofNat 114 (a.val+t.val*d.val)) = b
private def Red (r : Fin 114 → Bool) (o x : Nat) :=
  x < 113 ∧ r (Fin.ofNat 114 (o+x)) = true
private lemma triple_free {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1)
    (hn : ¬ Mono r) : NoTriple (Red r o) := by
  intro a d hd h₀ h₁ h₂
  obtain ⟨hb,hc⟩ := h₂
  apply hn
  refine ⟨true, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+2*d<114; omega, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  rcases (show t.val=0 ∨ t.val=1 ∨ t.val=2 by omega) with he|he|he
  · simpa [he] using h₀.2
  · simpa [he, Nat.add_assoc] using h₁.2
  · simpa [he, Nat.add_assoc] using hc
private lemma base_bit : ∀ d : Fin 12, 0 < d.val → ∀ t : Fin 11,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel
private lemma hit_at {r : Fin 114 → Bool} {o a d : Nat} (ho : o ≤ 1) (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+10*d < 113) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r o t := by
  by_contra! bad
  apply hn
  refine ⟨false, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+10*d<114; omega, ?_⟩
  intro t _
  have ht := Nat.mul_le_mul_right d (show t.val ≤ 10 by omega)
  have hm : ((base d) <<< (7*a)).testBit (7*(a+t.val*d)) = true := by
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using base_bit ⟨d,by omega⟩ hd t
  apply Bool.eq_false_iff.mpr
  intro hred
  exact bad _ hm ⟨by omega, by simpa [Nat.add_assoc] using hred⟩
private lemma hit_all {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1) (hn : ¬ Mono r) :
    Hits (Red r o) := by
  intro i
  dsimp only [pattern]
  have hd := Nat.mod_lt i (show 0 < 11 by omega)
  have ha := Nat.mod_lt (i/11) (show 0 < 113-10*(i%11+1) by omega)
  apply hit_at ho hn <;> omega
private lemma from_center {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1)
    (hr : r (Fin.ofNat 114 (o+53)) = true)
    (gap : ∀ x : Nat, 53 < x → x ≤ 57 → r (Fin.ofNat 114 (o+x)) = false) : Mono r := by
  by_contra hn
  have hred : Red r o 53 := ⟨by decide, hr⟩
  have hb : ∀ x, Red r o x → x ≤ 112 := fun _ hx => Nat.le_of_lt_succ hx.1
  refine complete (Red r o) hb (triple_free ho hn) (hit_all ho hn) ?_ ?_
  · exact mark_good (triple_free ho hn) hred (by decide)
  · intro x hx
    have h : ∀ i : Fin 113, (i.val ≤ 53 ∨ 57 < i.val) →
        available.testBit (7*i.val) = true := by decide +kernel
    refine h ⟨x,hx.1⟩ ?_
    change x ≤ 53 ∨ 57 < x
    by_contra! inside
    have hfalse := gap x inside.1 inside.2
    exact Bool.noConfusion (hfalse.symm.trans hx.2)
end OMA.Gap2
theorem sub_H2 : OMA.R_Green14_W_3_11_R1.H2 := by
  intro r j hl hu hr gap
  let o := 3 - j.val
  apply OMA.Gap2.from_center (r:=r) (o:=o) (by unfold o; omega)
  · rw [show o+53 = 56-j.val by unfold o; omega]
    exact hr
  · intro x h₁ h₂
    have bound : o+x < 114 := by unfold o; omega
    have he : (Fin.ofNat 114 (o+x)).val = o+x := Nat.mod_eq_of_lt bound
    exact gap (Fin.ofNat 114 (o+x)) (by rw [he]; unfold o; omega)
      (by rw [he]; unfold o; omega)
end
section
namespace OMA.Gap3
private def NoTriple (R : Nat → Prop) :=
  ∀ a d, 0 < d → R a → R (a+d) → R (a+2*d) → False
private lemma distinct_terms {R : Nat → Prop} (hn : NoTriple R) {u v w : Nat}
    (hu : R u) (hv : R v) (hw : R w) (he : u+w=2*v) (hne : u ≠ w) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact hn u (v-u) (by omega) hu (by simpa only [show u+(v-u)=v by omega] using hv)
      (by simpa only [show u+2*(v-u)=w by omega] using hw)
  · exact hn w (v-w) (by omega) hw (by simpa only [show w+(v-w)=v by omega] using hv)
      (by simpa only [show w+2*(v-w)=u by omega] using hu)
private structure Marks where
  rev : Nat
  dbl : Nat
  ev : Nat
  od : Nat
private def mark (q : Nat) : Marks :=
  ⟨1 <<< (7*(112-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0,
    if q%2=1 then 1 <<< (7*(q/2)) else 0⟩
private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩
private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (14*p)) >>> 784) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2)))
private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false
private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 112) : Good R (mark q) := by
  intro p t hp ht hne
  have h₁ : t+q ≠ 2*p := fun he =>
    distinct_terms hn ht hp hq he (by rintro rfl; omega)
  have h₂ : t+p ≠ 2*q := fun he => distinct_terms hn ht hq hp he hne
  have h₃ : p+q ≠ 2*t := fun he =>
    distinct_terms hn hp ht hq he (by rintro rfl; omega)
  have single (x i : Nat) : (1 <<< x : Nat).testBit i = decide (x=i) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  unfold forbidden mark
  split_ifs <;> simp only [Nat.testBit_or, Nat.testBit_shiftRight, single,
    Nat.testBit_shiftLeft, Nat.zero_testBit, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> intros <;> first | trivial | omega
private lemma join_good {R : Nat → Prop} {s u : Marks} (hs : Good R s) (hu : Good R u) :
    Good R (join s u) := by
  intro p t hp ht hn
  have h₁ := hs p t hp ht hn
  have h₂ := hu p t hp ht hn
  unfold forbidden at *
  unfold join
  split_ifs at * <;> simp_all [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
private def addRed (s : Marks) (a p : Nat) : Marks × Nat :=
  let bad := forbidden s p
  (join s (mark p), (a ^^^ (a &&& bad)) ||| (1 <<< (7*p)))
private def Bad (hit : (Nat → Prop) → Prop) (seed : Marks × Nat) :=
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 112) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False
private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]
private def convolution : Nat := 0x10000000000000000000800000000000000000040000000000000000002000000000000000000100000000000000000008000000000000000000400000000000000000020000000000000000001000000000000000000080000000000000000004000000000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000000000000000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000000000000000000000000000000000000000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000200000000000002000000000000020000000000000000000000000000000000000000000000000000000000000000000000000010000000000008000000000004000000000002000000000001000000000000800000000000400000000000200000000000100000000000080000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000200000020000002000000200000020000002000000200000020000002000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000080000400002000010000080000400002000010000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020008002000800200080020008002000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081
private def base (d : Nat) : Nat :=
  (convolution >>> (791 * (d-1))) % (1 <<< 791)
private def pattern (i : Nat) : Nat :=
  let d := i%11+1
  (base d) <<< (7*((i/11)%(113-10*d)))
private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t
private def pointIndex (x : Nat) : Nat :=
  ((0x33414c72d017803435dd7ab1735523c3d6400493ee673150011808abd72260787c62db40598092e0000509290e31903c53d580754a6207c2a509960308b2201fec1c862009b23553aad1d9bca00c37595c2d0be031efe011b6467a400d018043da2a8106276ec153ab40277002119bb9c025 : Nat) >>> (7*((x ^^^ (x-1))%131))) % 128
private def slotIndex (x : Nat) : Nat :=
  ((0x13365000000000000002448009f4aa9a0000004ec0001e0351aef78550000006740024800084870800000c140037b440000bd00002a000003e9000000000000000002a0000000000000300000052c20000000001c800000026958000000660171905ac0000000000000000000428ed33a25800000043000b00001797928d0000004360000000065e4609000044e000000d10000010e2ce00000120000000000001f0000b8400000000000000003b80c400000000234279616a029c000000ac0000000027028000000044001302ef07c5088b10200052c140ff0000fc3b10f3b2000000612c4454000b536200000000000000000000000008c8001a8000000004d64b4c2150000820000002b2000000003d315c000550b29f89f95c13400000123136018ea0000009dc001511180000007d00000000037648c64000395b2530000002764956b000000000000000008f0cc0000000000000016ebb0f7800518dc08214f1e4b04dd8000000000a0001922580000031e000000041a600139800000a2cbdb0400e00000000000f7c2915a08c7d00000000079400000000000e237d0001dd2504b17d10400000142200003675f40d1ea1dd620000bc0001da0000010e000198000000000012a0970001280012b000fd05c000000add080001c8c8c000001de001f50000008c460000000000000000903d4000091240006a9f34a432c000001e800000000000000001d34c2000000b30006b8e38000002fc4e96089816c000002b6000000002ec000000000006cd4c0743b6001b88000007a0120fd5f1188c7000000d14000000fc000000000001b903940000000388000000009725e0920011f9fc0006c80000045400006000206000001360000000000077c2046c80000000171000000000000000008a00000065c0342e8000886c0de0dd0005c4000cd0008f47baf90d28cc0002f64a0000000000000000124604000000000000000000000000074027112000000000008140000000070c00000000b0c000005dc0000f23e0001f0000001cec6c002cc18e000000083244dd401a8000630002a225e00000000372000003460000005311e29a0000000070c000003915140000000000000000000000a59a20000004687523246c0000000000006c000f9000000df023000000b28005c8000000004960000712a428904d30000e600135108000000c80003fa000d380000000000000344000e48ad5ae00000000000000700c60000006111f4260002d2ae00074540a5600065c000000f6001e98000000015c1c611418000143000000000004ea001a880061a000de9453a47c40000033400008ad824224000000456000848000003cc00141000598003ff0006181288800079000000000000003870000a80000000000151800000a7c2880a2ae000001870010280021e40c0009102900000042b03304000001cf000000670df00000000058000000170001a4000be00000038cff0001580017b800000000b6000000254000003700000003a000000b780000060c0000035e190dd0ab82a001ae253226b34000000000000008f000ecc000000000000000021ac39131a5000000350000000c800000000000ce0c3000c3c0000000000000000228000003bd000854e703b5da2f03f9a41f4000ff8000001d4000000000000000013c0009a249000ce40d00000000080b880580000000000000000163000000000e90007c800021000aad2e800116140fd000000115ad8000001ac23819000ab400330000014000000000019d800000a243780000013800000000000000000000000000000000800294000000000000006340000030a0007b39c000250000002aa0005d80000004800000000000000dc0000000000054200000436000000f33a8000000000000000000000000064458065000000390000000600019973a001d380000091d8d0002ee001c900010c270000b40000006c2a00000006b01d000d98003c82c8000592aa000000201350004e8420000004e45e9de0003e000000000528e28004520018c21d000000588000000011a8001940012f87a01e000000002ac0000001c0000000b295000000000003a000038000000000000000001b0318000000000000069e30400000002000000007ea0000016e28c000000ee0000c215800000000000870bc1a00000000014c0008256c68c0000000079c0000000042cb828d026000000000f2000000006e40014b8000000000005c0005387121f4fe000000000009a55aa6c5580000801f41459c5b02d422b2c000ec33645c94867000d6800144150000510001bc2a541000066000002e30406b4000004e800000000000604002c2000000860420005b4000001fc17c7580b0000e000000000001be3b2000000000002600f4002093f624c00000 : Nat) >>> (11*((x ^^^ (x-1))%1259))) % 2048
private def slots : Nat := 0x40810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810000000000000000000000000000000000000000000000000000008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000
private def high : Nat := slots <<< 6
private def fieldMask : Nat := slots * 127
private def erase (a p : Nat) := a ^^^ (a &&& (1 <<< (7*p)))
private lemma erase_safe {R : Nat → Prop} {a p : Nat}
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : ¬R p) :
    ∀ x, R x → (erase a p).testBit (7*x) = true := by
  intro t ht
  have hne : p ≠ t := fun he => hp (he ▸ ht)
  simp [erase, Nat.testBit_xor, ha t ht, Nat.shiftLeft_eq, hne]
private def suggest (a red : Nat) : Nat :=
  let sums := Nat.land (Nat.mul (a + 5 * red) convolution) fieldMask
  let z := Nat.land (Nat.sub high sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 1 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 2 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 3 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 4 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (high + 5 * slots) sums) high
  bif !(Nat.beq z 0) then slotIndex z else 1243
private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| (1 <<< (7*p)))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1
private def choose (s : State) (slot rest : Nat) : Nat :=
  if slot < 1243 then pointIndex rest else
    let free := s.1.2 ^^^ s.2
    let back := free &&& 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    pointIndex (if back = 0 then free else back)
private def visit : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    if rest = 0 then true else
      let p := choose s slot rest
      visit fuel (leftStep s p) &&
        (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))
private theorem visit_sound (fuel : Nat) (s : State) (hw : visit fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero => simp [visit] at hw
  | succ fuel ih =>
    intro R bound hn hit hs ha
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    let p := choose s slot rest
    obtain ⟨t,hbit,ht⟩ := hit slot
    have hr : rest.testBit (7*t) = true := by simp [rest, hbit, ha t ht]
    have nonempty : rest ≠ 0 := by intro h; simp [h] at hr
    change (if rest = 0 then true else visit fuel (leftStep s p) &&
      (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))) = true at hw
    rw [if_neg nonempty, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
    by_cases hp : R p
    · exact ih _ hw.1 R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
    · rcases hw.2 with hsingle | hright
      · rw [hsingle, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hr
        exact hp ((show t = p by have := of_decide_eq_true hr; omega) ▸ ht)
      · exact ih _ hright R bound hn hit hs (erase_safe ha hp)
private def available : Nat := 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081000000000000000204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081
private def initial : State := ((mark 51, available), 1 <<< (7*51))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
private theorem complete : Closed initial :=
  visit_sound 52 initial (by decide +kernel)
private def Mono (r : Fin 114 → Bool) := ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧
  a.val + (if b then 2 else 10) * d.val < 114 ∧
  ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) →
    r (Fin.ofNat 114 (a.val+t.val*d.val)) = b
private def Red (r : Fin 114 → Bool) (o x : Nat) :=
  x < 113 ∧ r (Fin.ofNat 114 (o+x)) = true
private lemma triple_free {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1)
    (hn : ¬ Mono r) : NoTriple (Red r o) := by
  intro a d hd h₀ h₁ h₂
  obtain ⟨hb,hc⟩ := h₂
  apply hn
  refine ⟨true, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+2*d<114; omega, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  rcases (show t.val=0 ∨ t.val=1 ∨ t.val=2 by omega) with he|he|he
  · simpa [he] using h₀.2
  · simpa [he, Nat.add_assoc] using h₁.2
  · simpa [he, Nat.add_assoc] using hc
private lemma base_bit : ∀ d : Fin 12, 0 < d.val → ∀ t : Fin 11,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel
private lemma hit_at {r : Fin 114 → Bool} {o a d : Nat} (ho : o ≤ 1) (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+10*d < 113) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r o t := by
  by_contra! bad
  apply hn
  refine ⟨false, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+10*d<114; omega, ?_⟩
  intro t _
  have ht := Nat.mul_le_mul_right d (show t.val ≤ 10 by omega)
  have hm : ((base d) <<< (7*a)).testBit (7*(a+t.val*d)) = true := by
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using base_bit ⟨d,by omega⟩ hd t
  apply Bool.eq_false_iff.mpr
  intro hred
  exact bad _ hm ⟨by omega, by simpa [Nat.add_assoc] using hred⟩
private lemma hit_all {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1) (hn : ¬ Mono r) :
    Hits (Red r o) := by
  intro i
  dsimp only [pattern]
  have hd := Nat.mod_lt i (show 0 < 11 by omega)
  have ha := Nat.mod_lt (i/11) (show 0 < 113-10*(i%11+1) by omega)
  apply hit_at ho hn <;> omega
private lemma from_center {r : Fin 114 → Bool} {o : Nat} (ho : o ≤ 1)
    (hr : r (Fin.ofNat 114 (o+51)) = true)
    (gap : ∀ x : Nat, 51 < x → x ≤ 59 → r (Fin.ofNat 114 (o+x)) = false) : Mono r := by
  by_contra hn
  have hred : Red r o 51 := ⟨by decide, hr⟩
  have hb : ∀ x, Red r o x → x ≤ 112 := fun _ hx => Nat.le_of_lt_succ hx.1
  refine complete (Red r o) hb (triple_free ho hn) (hit_all ho hn) ?_ ?_
  · exact mark_good (triple_free ho hn) hred (by decide)
  · intro x hx
    have h : ∀ i : Fin 113, (i.val ≤ 51 ∨ 59 < i.val) →
        available.testBit (7*i.val) = true := by decide +kernel
    refine h ⟨x,hx.1⟩ ?_
    change x ≤ 51 ∨ 59 < x
    by_contra! inside
    have hfalse := gap x inside.1 inside.2
    exact Bool.noConfusion (hfalse.symm.trans hx.2)
end OMA.Gap3
theorem sub_H3 : OMA.R_Green14_W_3_11_R1.H3 := by
  intro r j hl hu hr gap
  let o := 5 - j.val
  apply OMA.Gap3.from_center (r:=r) (o:=o) (by unfold o; omega)
  · rw [show o+51 = 56-j.val by unfold o; omega]
    exact hr
  · intro x h₁ h₂
    have bound : o+x < 114 := by unfold o; omega
    have he : (Fin.ofNat 114 (o+x)).val = o+x := Nat.mod_eq_of_lt bound
    exact gap (Fin.ofNat 114 (o+x)) (by rw [he]; unfold o; omega)
      (by rw [he]; unfold o; omega)
end
theorem OMA.solution : type_of% @Green14.W_3_11 :=
  OMA.R_Green14_W_3_11_R1.main sub_H1 sub_H2 sub_H3
