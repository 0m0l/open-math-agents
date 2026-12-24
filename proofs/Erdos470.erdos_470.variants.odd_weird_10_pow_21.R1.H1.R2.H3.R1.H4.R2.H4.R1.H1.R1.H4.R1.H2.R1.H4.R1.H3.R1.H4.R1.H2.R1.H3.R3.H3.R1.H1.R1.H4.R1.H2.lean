import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H4_R1
namespace OddWire
open Finset ArithmeticFunction

/-!
Two-site arithmetic tensor geometry, in the coordinates needed below.
See OpenAI, Arithmetic tensor geometry (Dec 11, 2026), section 2.
The shared binary index is I₂. The transferred tensor is Z/4.
We allow an entrywise multiple of 8 and an error of at most 1/4
in each entry. Clearing denominators, a rank loss would force the
perturbed determinant to be divisible by 32. Its size lies in [8,26].
This direct minor bound avoids rounding a logarithmic rank estimate.
-/
def closeEntry (z t : ℤ) : Prop := 15 ≤ (z-t+16)%32 ∧ (z-t+16)%32 ≤ 17

instance (z t : ℤ) : Decidable (closeEntry z t) := by
  unfold closeEntry
  infer_instance

theorem twoErrorCut (a b c d : ℤ)
    (ha : closeEntry a 4) (hb : closeEntry b 0)
    (hc : closeEntry c 0) (hd : closeEntry d 4) :
    a*d ≠ b*c := by
  have split (z t : ℤ) (h : closeEntry z t) :
      ∃ u v : ℤ, z = u+32*v ∧ t-1 ≤ u ∧ u ≤ t+1 := by
    unfold closeEntry at h
    exact ⟨(z-t+16)%32+t-16, (z-t+16)/32, by omega⟩
  obtain ⟨A,i,rfl,ha₁,ha₂⟩ := split _ _ ha
  obtain ⟨B,j,rfl,hb₁,hb₂⟩ := split _ _ hb
  obtain ⟨C,k,rfl,hc₁,hc₂⟩ := split _ _ hc
  obtain ⟨D,l,rfl,hd₁,hd₂⟩ := split _ _ hd
  intro h
  have he : A*D-B*C = 32*(B*k+C*j+32*j*k-A*l-D*i-32*i*l) := by
    linear_combination h
  have e : 9 ≤ A*D ∧ A*D ≤ 25 := by
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ A-3 by omega) (show 0 ≤ D-3 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ 5-A by omega) (show 0 ≤ D by omega)]
  have f : -1 ≤ B*C ∧ B*C ≤ 1 := by
    have : B = -1 ∨ B = 0 ∨ B = 1 := by omega
    rcases this with rfl|rfl|rfl <;> simp <;> omega
  omega

def Using (s : Finset ℕ) (u : ℕ) : Prop :=
  ∃ t ⊆ s, ∑ i ∈ t, i = u

theorem Using.mono {s t : Finset ℕ} {u : ℕ} (h : Using s u) (hst : s ⊆ t) : Using t u := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨v,hv.trans hst,e⟩

theorem Using.adjoin {s : Finset ℕ} {d u : ℕ} (h : Using s u) (hd : d ∉ s) :
    Using (insert d s) (d+u) := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨insert d v, insert_subset_insert _ hv, sum_insert (fun h => hd (hv h))⟩

def ways : List ℕ → ℕ → ℕ
  | [], t => if t = 0 then 1 else 0
  | d :: ds, t => ways ds t + if d ≤ t then ways ds (t-d) else 0

theorem hit {ds : List ℕ} (h : ds.Nodup) {t : ℕ} (hw : ways ds t ≠ 0) :
    Using ds.toFinset t := by
  induction ds generalizing t with
  | nil =>
    simp [ways] at hw
    exact ⟨∅,empty_subset _,by simp [hw]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons]
    by_cases hz : ways ds t = 0
    · rw [ways,hz,zero_add] at hw
      split at hw
      · rename_i he
        have hv := (ih h.2 hw).adjoin (d := d) (by simpa using h.1)
        rwa [Nat.add_sub_of_le he] at hv
      · contradiction
    · exact (ih h.2 hz).mono (subset_insert _ _)

/- The coefficient tensor for subset sums, cut between the requested
sum and the decision to use 1. Its two columns are the coefficients
of P and XP, where P is the product of 1+X^d for the other coins.
For each pair of requests we mix the rows by the Hadamard matrix
and project the columns by two short integer vectors. The two-error
bound forces both original rows to survive. -/
def coins : List ℕ := [3,5,9,15,25,27,45]
def seed : Finset ℕ := insert 1 coins.toFinset

def channel (x : ℕ) (i j : ℤ) : ℤ :=
  (ways coins x : ℤ)*i + (ways coins (x-1) : ℤ)*j

def wire (x y : ℕ) (i j k l : ℤ) : Prop :=
  closeEntry (channel x i j + channel y i j) 4 ∧
  closeEntry (channel x k l + channel y k l) 0 ∧
  closeEntry (channel x i j - channel y i j) 0 ∧
  closeEntry (channel x k l - channel y k l) 4

instance (x y : ℕ) (i j k l : ℤ) : Decidable (wire x y i j k l) := by
  unfold wire
  infer_instance

theorem blank {x : ℕ} (hx : 0 < x) (h : ¬ Using seed x) (i j : ℤ) : channel x i j = 0 := by
  have nd : coins.Nodup := by decide
  have a : ways coins x = 0 := by
    by_contra he
    exact h ((hit nd he).mono (subset_insert _ _))
  have b : ways coins (x-1) = 0 := by
    by_contra he
    have w := (hit nd he).adjoin (d := 1) (by decide)
    rw [Nat.add_sub_of_le hx] at w
    exact h w
  simp [channel,a,b]

theorem pairHit (x y : ℕ) (i j k l : ℤ) (hx : 0 < x) (hy : 0 < y)
    (h : wire x y i j k l) : Using seed x ∧ Using seed y := by
  have hr := twoErrorCut _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
  constructor
  · by_contra hn
    apply hr
    rw [blank hx hn,blank hx hn]
    ring
  · by_contra hn
    apply hr
    rw [blank hy hn,blank hy hn]
    ring
set_option maxHeartbeats 6000000 in
theorem seedFull (t : ℕ) (hl : 23 ≤ t) (hu : t ≤ 107) : Using seed t := by
  have h23 := pairHit 23 24 1 1 1 (-3) (by decide) (by decide) (by decide +kernel)
  have h25 := pairHit 25 26 0 2 3 (-1) (by decide) (by decide) (by decide +kernel)
  have h27 := pairHit 27 28 1 0 1 (-1) (by decide) (by decide) (by decide +kernel)
  have h29 := pairHit 29 30 1 0 (-3) 4 (by decide) (by decide) (by decide +kernel)
  have h31 := pairHit 31 32 1 1 (-1) 1 (by decide) (by decide) (by decide +kernel)
  have h33 := pairHit 33 34 0 1 (-4) 3 (by decide) (by decide) (by decide +kernel)
  have h35 := pairHit 35 38 0 2 3 (-1) (by decide) (by decide) (by decide +kernel)
  have h36 := pairHit 36 39 1 0 (-1) 2 (by decide) (by decide) (by decide +kernel)
  have h37 := pairHit 37 40 0 1 4 (-3) (by decide) (by decide) (by decide +kernel)
  have h41 := pairHit 41 42 1 0 (-3) 4 (by decide) (by decide) (by decide +kernel)
  have h43 := pairHit 43 44 0 1 (-4) 3 (by decide) (by decide) (by decide +kernel)
  have h45 := pairHit 45 46 (-3) (-5) 1 (-1) (by decide) (by decide) (by decide +kernel)
  have h47 := pairHit 47 48 1 0 1 (-4) (by decide) (by decide) (by decide +kernel)
  have h49 := pairHit 49 50 0 1 (-2) 2 (by decide) (by decide) (by decide +kernel)
  have h51 := pairHit 51 52 0 1 (-2) 2 (by decide) (by decide) (by decide +kernel)
  have h53 := pairHit 53 54 0 1 (-1) 1 (by decide) (by decide) (by decide +kernel)
  have h55 := pairHit 55 56 2 0 (-4) 2 (by decide) (by decide) (by decide +kernel)
  have h57 := pairHit 57 58 (-3) (-5) 1 (-1) (by decide) (by decide) (by decide +kernel)
  have h59 := pairHit 59 60 1 0 1 (-2) (by decide) (by decide) (by decide +kernel)
  have h61 := pairHit 61 62 0 1 (-4) 3 (by decide) (by decide) (by decide +kernel)
  have h63 := pairHit 63 69 1 0 (-3) 4 (by decide) (by decide) (by decide +kernel)
  have h64 := pairHit 64 71 0 1 2 (-1) (by decide) (by decide) (by decide +kernel)
  have h65 := pairHit 65 72 1 1 (-1) 3 (by decide) (by decide) (by decide +kernel)
  have h66 := pairHit 66 73 2 0 4 (-2) (by decide) (by decide) (by decide +kernel)
  have h67 := pairHit 67 75 0 2 (-2) 4 (by decide) (by decide) (by decide +kernel)
  have h68 := pairHit 68 76 2 0 4 (-2) (by decide) (by decide) (by decide +kernel)
  have h70 := pairHit 70 77 0 1 (-2) 3 (by decide) (by decide) (by decide +kernel)
  have h74 := pairHit 74 78 0 1 4 (-3) (by decide) (by decide) (by decide +kernel)
  have h79 := pairHit 79 80 0 1 2 (-2) (by decide) (by decide) (by decide +kernel)
  have h81 := pairHit 81 82 0 1 2 (-2) (by decide) (by decide) (by decide +kernel)
  have h83 := pairHit 83 84 1 2 (-1) 2 (by decide) (by decide) (by decide +kernel)
  have h85 := pairHit 85 86 2 0 (-4) 2 (by decide) (by decide) (by decide +kernel)
  have h87 := pairHit 87 88 0 1 2 (-2) (by decide) (by decide) (by decide +kernel)
  have h89 := pairHit 89 90 1 0 (-3) 4 (by decide) (by decide) (by decide +kernel)
  have h91 := pairHit 91 92 1 1 (-1) 1 (by decide) (by decide) (by decide +kernel)
  have h93 := pairHit 93 97 1 0 (-3) 4 (by decide) (by decide) (by decide +kernel)
  have h94 := pairHit 94 98 0 1 2 (-1) (by decide) (by decide) (by decide +kernel)
  have h95 := pairHit 95 99 1 0 (-1) 2 (by decide) (by decide) (by decide +kernel)
  have h96 := pairHit 96 100 0 1 4 (-3) (by decide) (by decide) (by decide +kernel)
  have h101 := pairHit 101 102 1 0 (-3) 4 (by decide) (by decide) (by decide +kernel)
  have h103 := pairHit 103 104 1 1 (-1) 1 (by decide) (by decide) (by decide +kernel)
  have h105 := pairHit 105 107 0 2 3 (-1) (by decide) (by decide) (by decide +kernel)
  have h106 := pairHit 106 23 1 1 (-1) 3 (by decide) (by decide) (by decide +kernel)
  by_cases e : t = 23
  · exact e.symm ▸ h23.1
  by_cases e : t = 24
  · exact e.symm ▸ h23.2
  by_cases e : t = 25
  · exact e.symm ▸ h25.1
  by_cases e : t = 26
  · exact e.symm ▸ h25.2
  by_cases e : t = 27
  · exact e.symm ▸ h27.1
  by_cases e : t = 28
  · exact e.symm ▸ h27.2
  by_cases e : t = 29
  · exact e.symm ▸ h29.1
  by_cases e : t = 30
  · exact e.symm ▸ h29.2
  by_cases e : t = 31
  · exact e.symm ▸ h31.1
  by_cases e : t = 32
  · exact e.symm ▸ h31.2
  by_cases e : t = 33
  · exact e.symm ▸ h33.1
  by_cases e : t = 34
  · exact e.symm ▸ h33.2
  by_cases e : t = 35
  · exact e.symm ▸ h35.1
  by_cases e : t = 38
  · exact e.symm ▸ h35.2
  by_cases e : t = 36
  · exact e.symm ▸ h36.1
  by_cases e : t = 39
  · exact e.symm ▸ h36.2
  by_cases e : t = 37
  · exact e.symm ▸ h37.1
  by_cases e : t = 40
  · exact e.symm ▸ h37.2
  by_cases e : t = 41
  · exact e.symm ▸ h41.1
  by_cases e : t = 42
  · exact e.symm ▸ h41.2
  by_cases e : t = 43
  · exact e.symm ▸ h43.1
  by_cases e : t = 44
  · exact e.symm ▸ h43.2
  by_cases e : t = 45
  · exact e.symm ▸ h45.1
  by_cases e : t = 46
  · exact e.symm ▸ h45.2
  by_cases e : t = 47
  · exact e.symm ▸ h47.1
  by_cases e : t = 48
  · exact e.symm ▸ h47.2
  by_cases e : t = 49
  · exact e.symm ▸ h49.1
  by_cases e : t = 50
  · exact e.symm ▸ h49.2
  by_cases e : t = 51
  · exact e.symm ▸ h51.1
  by_cases e : t = 52
  · exact e.symm ▸ h51.2
  by_cases e : t = 53
  · exact e.symm ▸ h53.1
  by_cases e : t = 54
  · exact e.symm ▸ h53.2
  by_cases e : t = 55
  · exact e.symm ▸ h55.1
  by_cases e : t = 56
  · exact e.symm ▸ h55.2
  by_cases e : t = 57
  · exact e.symm ▸ h57.1
  by_cases e : t = 58
  · exact e.symm ▸ h57.2
  by_cases e : t = 59
  · exact e.symm ▸ h59.1
  by_cases e : t = 60
  · exact e.symm ▸ h59.2
  by_cases e : t = 61
  · exact e.symm ▸ h61.1
  by_cases e : t = 62
  · exact e.symm ▸ h61.2
  by_cases e : t = 63
  · exact e.symm ▸ h63.1
  by_cases e : t = 69
  · exact e.symm ▸ h63.2
  by_cases e : t = 64
  · exact e.symm ▸ h64.1
  by_cases e : t = 71
  · exact e.symm ▸ h64.2
  by_cases e : t = 65
  · exact e.symm ▸ h65.1
  by_cases e : t = 72
  · exact e.symm ▸ h65.2
  by_cases e : t = 66
  · exact e.symm ▸ h66.1
  by_cases e : t = 73
  · exact e.symm ▸ h66.2
  by_cases e : t = 67
  · exact e.symm ▸ h67.1
  by_cases e : t = 75
  · exact e.symm ▸ h67.2
  by_cases e : t = 68
  · exact e.symm ▸ h68.1
  by_cases e : t = 76
  · exact e.symm ▸ h68.2
  by_cases e : t = 70
  · exact e.symm ▸ h70.1
  by_cases e : t = 77
  · exact e.symm ▸ h70.2
  by_cases e : t = 74
  · exact e.symm ▸ h74.1
  by_cases e : t = 78
  · exact e.symm ▸ h74.2
  by_cases e : t = 79
  · exact e.symm ▸ h79.1
  by_cases e : t = 80
  · exact e.symm ▸ h79.2
  by_cases e : t = 81
  · exact e.symm ▸ h81.1
  by_cases e : t = 82
  · exact e.symm ▸ h81.2
  by_cases e : t = 83
  · exact e.symm ▸ h83.1
  by_cases e : t = 84
  · exact e.symm ▸ h83.2
  by_cases e : t = 85
  · exact e.symm ▸ h85.1
  by_cases e : t = 86
  · exact e.symm ▸ h85.2
  by_cases e : t = 87
  · exact e.symm ▸ h87.1
  by_cases e : t = 88
  · exact e.symm ▸ h87.2
  by_cases e : t = 89
  · exact e.symm ▸ h89.1
  by_cases e : t = 90
  · exact e.symm ▸ h89.2
  by_cases e : t = 91
  · exact e.symm ▸ h91.1
  by_cases e : t = 92
  · exact e.symm ▸ h91.2
  by_cases e : t = 93
  · exact e.symm ▸ h93.1
  by_cases e : t = 97
  · exact e.symm ▸ h93.2
  by_cases e : t = 94
  · exact e.symm ▸ h94.1
  by_cases e : t = 98
  · exact e.symm ▸ h94.2
  by_cases e : t = 95
  · exact e.symm ▸ h95.1
  by_cases e : t = 99
  · exact e.symm ▸ h95.2
  by_cases e : t = 96
  · exact e.symm ▸ h96.1
  by_cases e : t = 100
  · exact e.symm ▸ h96.2
  by_cases e : t = 101
  · exact e.symm ▸ h101.1
  by_cases e : t = 102
  · exact e.symm ▸ h101.2
  by_cases e : t = 103
  · exact e.symm ▸ h103.1
  by_cases e : t = 104
  · exact e.symm ▸ h103.2
  by_cases e : t = 105
  · exact e.symm ▸ h105.1
  by_cases e : t = 107
  · exact e.symm ▸ h105.2
  by_cases e : t = 106
  · exact e.symm ▸ h106.1
  by_cases e : t = 23
  · exact e.symm ▸ h106.2
  omega

def Fill (s : Finset ℕ) (b : ℕ) := ∀ t, 23 ≤ t → t ≤ b → Using s t

theorem Fill.grow {s : Finset ℕ} {b : ℕ} (h : Fill s b) (d : ℕ) (hd : d ∉ s)
    (hle : d+22 ≤ b) : Fill (insert d s) (b+d) := by
  intro t ht hb
  by_cases he : t ≤ b
  · exact (h t ht he).mono (subset_insert _ _)
  have w := (h (t-d) (by omega) (by omega)).adjoin hd
  rwa [Nat.add_sub_of_le (show d ≤ t by omega)] at w

def Rep (n t : ℕ) := ∃ s : Finset ℕ, (∀ a ∈ s, a ∣ n) ∧ ∑ a ∈ s, a = t

theorem Rep.more {m n t : ℕ} (h : Rep m t) (hd : m ∣ n) : Rep n t := by
  obtain ⟨s,hs,e⟩ := h
  exact ⟨s,fun a ha => (hs a ha).trans hd,e⟩

def Bank (n b : ℕ) := ∀ t, 23 ≤ t → t ≤ b → Rep n t

theorem start : Bank 2025 1600 := by
  have h : Fill seed 107 := seedFull
  have h1 := h.grow 75 (by decide) (by decide)
  have h2 := h1.grow 81 (by decide) (by decide)
  have h3 := h2.grow 135 (by decide) (by decide)
  have h4 := h3.grow 225 (by decide) (by decide)
  have h5 := h4.grow 405 (by decide) (by decide)
  have h6 := h5.grow 675 (by decide) (by decide)
  intro t ht hu
  obtain ⟨s,hs,e⟩ := h6 t ht (by omega)
  refine ⟨s,?_,e⟩
  have hd : ∀ a ∈ ({675,405,225,135,81,75,1,3,5,9,15,25,27,45} : Finset ℕ),
      a ∣ 2025 := by decide
  intro a ha
  apply hd
  simpa [seed,coins] using hs ha

theorem packet {n d p u v : ℕ} (hp : 1 < p) (hd : d ∣ n) (hc : Nat.Coprime p d)
    (hu : Rep n u) (hv : Rep d v) : Rep (n*p) (p*u+v) := by
  obtain ⟨s,hs,rfl⟩ := hu
  obtain ⟨t,ht,rfl⟩ := hv
  refine ⟨(s.image (p * ·)) ∪ t,?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      rw [mul_comm n]
      exact Nat.mul_dvd_mul_left _ (hs _ hb)
    · exact dvd_mul_of_dvd_left ((ht a ha).trans hd) _
  · have dis : Disjoint (s.image (p * ·)) t := by
      apply disjoint_left.mpr
      intro a ha h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      have hpd : p ∣ d := (Nat.dvd_mul_right p b).trans (ht _ h)
      have := hc.gcd_eq_one
      rw [Nat.gcd_eq_left hpd] at this
      omega
    rw [sum_union dis, sum_image, Finset.mul_sum]
    intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) he

/- Each new layer uses the scaled old representation and one small,
coprime set of divisors carrying the residue. -/
theorem liftBank {n b p d : ℕ} (h : Bank n b) (hp : 1 < p)
    (hd : d ∣ n) (hc : Nat.Coprime p d) (hw : 24*p+23 ≤ b)
    (reserve : ∀ r < p, ∃ z, z ≤ 23+p ∧ z%p = r ∧ Rep d z) : Bank (n*p) (b*p) := by
  intro t ht hu
  by_cases he : t ≤ b
  · exact (h t ht he).more (Nat.dvd_mul_right _ _)
  obtain ⟨z,hz,heq,hrep⟩ := reserve (t%p) (Nat.mod_lt _ (by omega))
  let a := (t-z)/p
  have dv : p ∣ t-z := by
    have et := Nat.div_add_mod t p
    have ez := Nat.div_add_mod z p
    rw [show t-z = p*(t/p)-p*(z/p) by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have eq : p*a = t-z := Nat.mul_div_cancel' dv
  have al : 23 ≤ a := by
    by_contra ha
    have := Nat.mul_le_mul_left p (show a ≤ 22 by omega)
    rw [mul_comm p 22] at this
    omega
  have au : a ≤ b := by
    by_contra ha
    have := Nat.mul_lt_mul_of_pos_left (show b < a by omega) (show 0 < p by omega)
    rw [mul_comm p b] at this
    omega
  have hv := packet hp hd hc (h a al au) hrep
  rwa [show p*a+z = t by omega] at hv

theorem small5 (r : ℕ) (hr : r < 5) : ∃ z, z ≤ 23+5 ∧ z%5 = r ∧ Rep 81 z := by
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,by decide,∅,by simp,by simp⟩
  · exact ⟨1,by decide,by decide,{1},by decide,by decide⟩
  · exact ⟨12,by decide,by decide,{3,9},by decide,by decide⟩
  · exact ⟨3,by decide,by decide,{3},by decide,by decide⟩
  · exact ⟨4,by decide,by decide,{1,3},by decide,by decide⟩

theorem window {d b p : ℕ} (h : Bank d b) (hb : 23+p ≤ b) (r : ℕ) (hr : r < p) :
    ∃ z, z ≤ 23+p ∧ z%p = r ∧ Rep d z := by
  let z := 23 + ((p*23 + r - 23)%p)
  have he : 23 ≤ p*23 := by omega
  have hz : z ≤ 23+p := Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt _ (by omega))) _
  refine ⟨z,hz,?_,h z (Nat.le_add_right _ _) (by omega)⟩
  dsimp [z]
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : 23 ≤ p*23+r),Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

def Rich (n : ℕ) := ∃ b, n ≤ 2*b ∧ Bank n b

theorem Rich.step {n p d : ℕ} (h : Rich n) (hp : 1 < p)
    (hd : d ∣ n) (hc : Nat.Coprime p d) (hw : 48*p+46 ≤ n)
    (hr : ∀ r < p, ∃ z, z ≤ 23+p ∧ z%p = r ∧ Rep d z) : Rich (n*p) := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨b*p,?_,liftBank h hp hd hc (by omega) hr⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hb

theorem Rich.grow {n p d : ℕ} (h : Rich n) (hp : 1 < p)
    (hd : d ∣ n) (hc : Nat.Coprime p d) (hw : 48*p+46 ≤ n)
    (hr : ∀ r < p, ∃ z, z ≤ 23+p ∧ z%p = r ∧ Rep d z) (e : ℕ) : Rich (n*p^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    have hn : n ≤ n*p^e := Nat.le_mul_of_pos_right _ (by positivity)
    exact ih.step hp (dvd_mul_of_dvd_left hd _) hc (hw.trans hn) hr


theorem fresh {n p : ℕ} (h : Rich n) (hp : p.Prime) (hc : p.Coprime n)
    (hw : 48*p+46 ≤ n) (e : ℕ) : Rich (n*p^e) := by
  obtain ⟨b,hb,hb'⟩ := h
  exact Rich.grow ⟨b,hb,hb'⟩ hp.one_lt (dvd_refl n) hc hw (window hb' (by omega)) e

theorem basic {a : ℕ} (ha : 2 ≤ a) : Rich (3^4*5^a) := by
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add,← mul_assoc,show 3^4*5^2 = 2025 by decide]
  have h : Rich 2025 := ⟨1600,by decide,start⟩
  exact h.grow (by decide : 1 < 5) (by decide : 81 ∣ 2025) (by decide)
    (by decide) small5 f


theorem excessUpper {n p : ℕ} (pn : 0 < n) (hp : p.Prime) (hl : 5 ≤ p) (dv : p ∣ n)
    (defic : ∀ d ∈ n.properDivisors, d.Deficient) :
    2 * sigma 1 n < 5*n := by
  obtain ⟨m,rfl⟩ := dv
  have pm : 0 < m := Nat.pos_of_mul_pos_left pn
  have dm := defic m (Nat.mem_properDivisors.mpr
    ⟨Nat.dvd_mul_left m p,by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pm⟩)
  have ss : (p*m).divisors ⊆ m.divisors.image (p * ·) ∪ m.divisors := by
    intro x hx
    have xd := Nat.dvd_of_mem_divisors hx
    by_cases h : p ∣ x
    · obtain ⟨y,rfl⟩ := h
      exact mem_union_left _ (mem_image.mpr
        ⟨y,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos xd,pm.ne'⟩,rfl⟩)
    · exact mem_union_right _ (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left xd,pm.ne'⟩)
  have si : ∑ x ∈ m.divisors.image (p * ·), x = p * ∑ x ∈ m.divisors, x := by
    rw [sum_image,Finset.mul_sum]
    intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  have se := sum_union_inter (s₁ := m.divisors.image (p * ·)) (s₂ := m.divisors) (f := fun x => x)
  have le := sum_le_sum_of_subset (f := fun x : ℕ => x) ss
  have hs : ∑ x ∈ m.divisors, x < 2*m := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at dm
    omega
  have h1 := Nat.mul_lt_mul_of_pos_left hs hp.pos
  have h2 := Nat.mul_le_mul_right m hl
  rw [sigma_one_apply]
  rw [show p*(2*m) = 2*(p*m) by ring] at h1
  omega

theorem tiny {n t : ℕ} (h : 2025 ∣ n) (ht : 0 < t) (u : t < 23) (d : 6 ∣ t) :
    Rep n t := by
  suffices Rep 2025 t from this.more h
  have : t = 6 ∨ t = 12 ∨ t = 18 := by omega
  rcases this with rfl|rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{3,15},by decide,by decide⟩

theorem finish {n : ℕ} (h : Rich n) (dv : 2025 ∣ n)
    (gap : 6 ∣ sigma 1 n ∨ 2*n+23 ≤ sigma 1 n)
    (hw : n.Weird) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨ha,hn⟩ := hw
  unfold Nat.Abundant at ha
  have pn : 0 < n := by
    by_contra he
    have : n = 0 := by omega
    simp [this] at ha
  have hu := excessUpper pn (by decide : Nat.Prime 5) (by decide) (dvd_trans (by decide) dv) hd
  have h3 : 3 ∣ n := dvd_trans (by decide) dv
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at hu gap
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ht : 0 < t := by dsimp [t]; omega
  have hl : 2*t < n := by dsimp [t]; omega
  have ht' : Rep n t := by
    by_cases hx : 23 ≤ t
    · exact h t hx (by omega)
    · apply tiny dv ht (by omega)
      dsimp [t] at *
      omega
  obtain ⟨s,hs,eq⟩ := ht'
  have ss : s ⊆ n.properDivisors := by
    intro a hmem
    have le : a ≤ ∑ i ∈ s, i := single_le_sum (f := fun x : ℕ => x)
      (fun i _ => Nat.zero_le _) hmem
    exact Nat.mem_properDivisors.mpr ⟨hs _ hmem,by omega⟩
  apply hn
  refine ⟨pn,n.properDivisors \ s,sdiff_subset,?_⟩
  have add := sum_sdiff ss (f := fun x : ℕ => x)
  dsimp [t] at eq
  omega

theorem primeSig {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  rw [sigma_one_apply,hp.divisors,sum_insert (by simp; have := hp.one_lt; omega),
    sum_singleton,add_comm]

theorem sigGrow {n p : ℕ} (hp : p.Prime) (hc : p.Coprime n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc.symm,primeSig hp]

theorem six {n p : ℕ} (hp : p.Prime) (hc : p.Coprime n) (hs : 6 ∣ p+1) :
    6 ∣ sigma 1 (n*p) := by
  rw [sigGrow hp hc]
  exact dvd_mul_of_dvd_right hs _

theorem boost {x y a b r c : ℕ} (h : a*x ≤ b*y) (hr : r ≤ c) :
    (a*(c+1))*(x*r) ≤ (b*c)*(y*(r+1)) := by
  calc
    _ = a*x*((c+1)*r) := by ring
    _ ≤ b*y*(c*(r+1)) := Nat.mul_le_mul h (by nlinarith only [hr])
    _ = _ := by ring

theorem apart {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p ≠ q) :
    p.Coprime q := (Nat.coprime_primes hp hq).mpr he


/- An integral arithmetic-geometric mean estimate for six factors. -/
theorem triple (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  have sq (x y : ℕ) : 2*x*y ≤ x^2+y^2 := by
    rcases le_total x y with h|h <;> obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h <;> nlinarith
  have t : 3*(a*b+b*c+c*a) ≤ (a+b+c)^2 := by
    nlinarith only [sq a b,sq b c,sq c a]
  have u : 9*(a*b*c) ≤ (a+b+c)*(a*b+b*c+c*a) := by
    nlinarith only [Nat.mul_le_mul_left a (sq b c),Nat.mul_le_mul_left b (sq c a),
      Nat.mul_le_mul_left c (sq a b)]
  nlinarith only [u,Nat.mul_le_mul_left (a+b+c) t]

theorem sixMean (a b c d e f : ℕ) :
    6^6*(a*b*c*d*e*f) ≤ ((a+b+c)+(d+e+f))^6 := by
  have t (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
    rcases le_total x y with h|h <;> obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h <;> nlinarith
  calc
    _ = 4^3 * ((27*(a*b*c))*(27*(d*e*f))) := by ring
    _ ≤ 4^3 * ((a+b+c)^3 * (d+e+f)^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (triple a b c) (triple d e f))
    _ = (4*((a+b+c)*(d+e+f)))^3 := by rw [← mul_pow,← mul_pow]
    _ ≤ (((a+b+c)+(d+e+f))^2)^3 := Nat.pow_le_pow_left (t _ _) _
    _ = _ := by rw [← pow_mul]

theorem liftMean {x y w : ℕ}  (lx : x ≤ w^6)
    (hy : 6^6*x^5 ≤ y^6) : 6*x ≤ w*y := by
  have h : (6*x)^6 ≤ (w*y)^6 := by
    calc
      _ = x*(6^6*x^5) := by ring
      _ ≤ w^6*y^6 := Nat.mul_le_mul lx hy
      _ = _ := (mul_pow w y 6).symm
  exact le_of_not_gt fun he => (not_lt_of_ge h) (Nat.pow_lt_pow_left he (by decide))

set_option maxHeartbeats 1500000 in
theorem spread {p r s t u v w : ℕ} 
    (lx : p*r*s*t*u*v ≤ w^6) :
    (w+6)*(p*r*s*t*u*v) ≤ w*((p+1)*(r+1)*(s+1)*(t+1)*(u+1)*(v+1)) := by
  let y := (r*s*t*u*v+p*s*t*u*v+p*r*t*u*v)+(p*r*s*u*v+p*r*s*t*v+p*r*s*t*u)
  have hy : 6^6*(p*r*s*t*u*v)^5 ≤ y^6 := by
    rw [show (p*r*s*t*u*v)^5 =
        (r*s*t*u*v)*(p*s*t*u*v)*(p*r*t*u*v)*(p*r*s*u*v)*(p*r*s*t*v)*(p*r*s*t*u) by ring]
    exact sixMean _ _ _ _ _ _
  have small : p*r*s*t*u*v+y ≤ (p+1)*(r+1)*(s+1)*(t+1)*(u+1)*(v+1) := by
    dsimp [y]
    simp only [add_mul,mul_add,mul_one,one_mul]
    omega
  rw [add_mul]
  exact (Nat.add_le_add_left (liftMean lx hy) _).trans
    (by rw [← mul_add]; exact Nat.mul_le_mul_left _ small)
theorem sixSig {p r s t u v : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime)
    (lp : 37 ≤ p) (lr : p < r) (ls : r < s) (lt : s < t) (lu : t < u) (lv : u < v) (e : ℕ) :
    sigma 1 (3^4*5^e*31*p*r*s*t*u*v) = sigma 1 (3^4*5^e*31)*((p+1)*(r+1)*(s+1)*(t+1)*(u+1)*(v+1)) := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h31 : Nat.Prime 31 := by decide
  have cp := (((apart hp h3 (by omega)).pow_right 4).mul_right
      ((apart hp h5 (by omega)).pow_right e)).mul_right
      ((apart hp h31 (by omega)))
  have cr := ((((apart hr h3 (by omega)).pow_right 4).mul_right
      ((apart hr h5 (by omega)).pow_right e)).mul_right
      ((apart hr h31 (by omega)))).mul_right
      ((apart hr hp (by omega)))
  have cs := (((((apart hs h3 (by omega)).pow_right 4).mul_right
      ((apart hs h5 (by omega)).pow_right e)).mul_right
      ((apart hs h31 (by omega)))).mul_right
      ((apart hs hp (by omega)))).mul_right
      ((apart hs hr (by omega)))
  have ct := ((((((apart ht h3 (by omega)).pow_right 4).mul_right
      ((apart ht h5 (by omega)).pow_right e)).mul_right
      ((apart ht h31 (by omega)))).mul_right
      ((apart ht hp (by omega)))).mul_right
      ((apart ht hr (by omega)))).mul_right
      ((apart ht hs (by omega)))
  have cu := (((((((apart hu h3 (by omega)).pow_right 4).mul_right
      ((apart hu h5 (by omega)).pow_right e)).mul_right
      ((apart hu h31 (by omega)))).mul_right
      ((apart hu hp (by omega)))).mul_right
      ((apart hu hr (by omega)))).mul_right
      ((apart hu hs (by omega)))).mul_right
      ((apart hu ht (by omega)))
  have cv := ((((((((apart hv h3 (by omega)).pow_right 4).mul_right
      ((apart hv h5 (by omega)).pow_right e)).mul_right
      ((apart hv h31 (by omega)))).mul_right
      ((apart hv hp (by omega)))).mul_right
      ((apart hv hr (by omega)))).mul_right
      ((apart hv hs (by omega)))).mul_right
      ((apart hv ht (by omega)))).mul_right
      ((apart hv hu (by omega)))
  rw [sigGrow hv cv,
    sigGrow hu cu,
    sigGrow ht ct,
    sigGrow hs cs,
    sigGrow hr cr,
    sigGrow hp cp]
  simp only [mul_assoc]



/- The first three prime powers are followed by six increasing primes.
Only their order, lower bound and total product bound enter this step. -/
set_option maxHeartbeats 5000000 in
theorem closeCase {p r s t u v : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime)
    (lp : p = 37) (lr : p < r) (ls : r < s) (lt : s < t) (lu : t < u) (lv : u < v) {a b i j k l m o : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (ho : 1 ≤ o)
    (hn : 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o < 10^21) (hw : (3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o).Weird)
    (hd : ∀ d ∈ (3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o).properDivisors, d.Deficient) : False := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h31 : Nat.Prime 31 := by decide
  have pow31 : 31 ≤ 31^b := by simpa using Nat.pow_le_pow_right h31.pos hb
  have powp : p ≤ p^i := by simpa using Nat.pow_le_pow_right hp.pos hi
  have powr : r ≤ r^j := by simpa using Nat.pow_le_pow_right hr.pos hj
  have pows : s ≤ s^k := by simpa using Nat.pow_le_pow_right hs.pos hk
  have powt : t ≤ t^l := by simpa using Nat.pow_le_pow_right ht.pos hl
  have powu : u ≤ u^m := by simpa using Nat.pow_le_pow_right hu.pos hm
  have powv : v ≤ v^o := by simpa using Nat.pow_le_pow_right hv.pos ho
  have rich2 := basic (by omega : 2 ≤ a)
  have dv2 : 2025 ∣ 3^4*5^a := Nat.mul_dvd_mul (dvd_refl (3^4 : ℕ)) (Nat.pow_dvd_pow 5 (by omega : 2 ≤ a))
  have lo2 : 2025 ≤ 3^4*5^a := Nat.mul_le_mul_left (3^4) (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a))
  have cp31 := ((apart h31 h3 (by omega)).pow_right 4).mul_right
      ((apart h31 h5 (by omega)).pow_right a)
  have rich3 := fresh rich2 h31 cp31 (by omega) b
  have dv3 := dvd_mul_of_dvd_left dv2 (31^b)
  have lo3 : 46575 ≤ 3^4*5^a*31^b := Nat.mul_le_mul lo2 (by omega : 23 ≤ 31^b)
  have up : p < 528 := by
    by_contra he
    have h : 46575*528*528*528*528*528*528 ≤ 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o := by
      gcongr <;> omega
    exact (not_le_of_gt hn) ((by decide : 10^21 ≤ 46575*528*528*528*528*528*528).trans h)
  have cpp := (((apart hp h3 (by omega)).pow_right 4).mul_right
      ((apart hp h5 (by omega)).pow_right a)).mul_right
      ((apart hp h31 (by omega)).pow_right b)
  have rich4 := fresh rich3 hp cpp (by omega) i
  have dv4 := dvd_mul_of_dvd_left dv3 (p^i)
  have lo4 : 1350675 ≤ 3^4*5^a*31^b*p^i := Nat.mul_le_mul lo3 (by omega : 29 ≤ p^i)
  have ur : r < 942 := by
    by_contra he
    have h : 1350675*942*942*942*942*942 ≤ 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o := by
      gcongr <;> omega
    exact (not_le_of_gt hn) ((by decide : 10^21 ≤ 1350675*942*942*942*942*942).trans h)
  have cpr := ((((apart hr h3 (by omega)).pow_right 4).mul_right
      ((apart hr h5 (by omega)).pow_right a)).mul_right
      ((apart hr h31 (by omega)).pow_right b)).mul_right
      ((apart hr hp (by omega)).pow_right i)
  have rich5 := fresh rich4 hr cpr (by omega) j
  have dv5 := dvd_mul_of_dvd_left dv4 (r^j)
  have lo5 : 39169575 ≤ 3^4*5^a*31^b*p^i*r^j := Nat.mul_le_mul lo4 (by omega : 29 ≤ r^j)
  have us : s < 2248 := by
    by_contra he
    have h : 39169575*2248*2248*2248*2248 ≤ 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o := by
      gcongr <;> omega
    exact (not_le_of_gt hn) ((by decide : 10^21 ≤ 39169575*2248*2248*2248*2248).trans h)
  have cps := (((((apart hs h3 (by omega)).pow_right 4).mul_right
      ((apart hs h5 (by omega)).pow_right a)).mul_right
      ((apart hs h31 (by omega)).pow_right b)).mul_right
      ((apart hs hp (by omega)).pow_right i)).mul_right
      ((apart hs hr (by omega)).pow_right j)
  have rich6 := fresh rich5 hs cps (by omega) k
  have dv6 := dvd_mul_of_dvd_left dv5 (s^k)
  have lo6 : 1135917675 ≤ 3^4*5^a*31^b*p^i*r^j*s^k := Nat.mul_le_mul lo5 (by omega : 29 ≤ s^k)
  have ut : t < 9585 := by
    by_contra he
    have h : 1135917675*9585*9585*9585 ≤ 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o := by
      gcongr <;> omega
    exact (not_le_of_gt hn) ((by decide : 10^21 ≤ 1135917675*9585*9585*9585).trans h)
  have cpt := ((((((apart ht h3 (by omega)).pow_right 4).mul_right
      ((apart ht h5 (by omega)).pow_right a)).mul_right
      ((apart ht h31 (by omega)).pow_right b)).mul_right
      ((apart ht hp (by omega)).pow_right i)).mul_right
      ((apart ht hr (by omega)).pow_right j)).mul_right
      ((apart ht hs (by omega)).pow_right k)
  have rich7 := fresh rich6 ht cpt (by omega) l
  have dv7 := dvd_mul_of_dvd_left dv6 (t^l)
  have lo7 : 32941612575 ≤ 3^4*5^a*31^b*p^i*r^j*s^k*t^l := Nat.mul_le_mul lo6 (by omega : 29 ≤ t^l)
  have uu : u < 174312 := by
    by_contra he
    have h : 32941612575*174312*174312 ≤ 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o := by
      gcongr <;> omega
    exact (not_le_of_gt hn) ((by decide : 10^21 ≤ 32941612575*174312*174312).trans h)
  have cpu := (((((((apart hu h3 (by omega)).pow_right 4).mul_right
      ((apart hu h5 (by omega)).pow_right a)).mul_right
      ((apart hu h31 (by omega)).pow_right b)).mul_right
      ((apart hu hp (by omega)).pow_right i)).mul_right
      ((apart hu hr (by omega)).pow_right j)).mul_right
      ((apart hu hs (by omega)).pow_right k)).mul_right
      ((apart hu ht (by omega)).pow_right l)
  have rich8 := fresh rich7 hu cpu (by omega) m
  have dv8 := dvd_mul_of_dvd_left dv7 (u^m)
  have lo8 : 955306764675 ≤ 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m := Nat.mul_le_mul lo7 (by omega : 29 ≤ u^m)
  have uv : v < 1046784172 := by
    by_contra he
    have h : 955306764675*1046784172 ≤ 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o := by
      gcongr <;> omega
    exact (not_le_of_gt hn) ((by decide : 10^21 ≤ 955306764675*1046784172).trans h)
  have cpv := ((((((((apart hv h3 (by omega)).pow_right 4).mul_right
      ((apart hv h5 (by omega)).pow_right a)).mul_right
      ((apart hv h31 (by omega)).pow_right b)).mul_right
      ((apart hv hp (by omega)).pow_right i)).mul_right
      ((apart hv hr (by omega)).pow_right j)).mul_right
      ((apart hv hs (by omega)).pow_right k)).mul_right
      ((apart hv ht (by omega)).pow_right l)).mul_right
      ((apart hv hu (by omega)).pow_right m)
  have rich9 := fresh rich8 hv cpv (by omega) o
  have dv9 := dvd_mul_of_dvd_left dv8 (v^o)

  apply finish rich9 dv9 _ hw hd
  by_cases ea : a = 3
  · left
    rw [show 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o = 3^4*31^b*p^i*r^j*s^k*t^l*u^m*v^o*5^3 by rw [ea]; ac_rfl]
    have cc := ((((((((apart h5 h3 (by omega)).pow_right 4).mul_right
      ((apart h5 h31 (by omega)).pow_right b)).mul_right
      ((apart h5 hp (by omega)).pow_right i)).mul_right
      ((apart h5 hr (by omega)).pow_right j)).mul_right
      ((apart h5 hs (by omega)).pow_right k)).mul_right
      ((apart h5 ht (by omega)).pow_right l)).mul_right
      ((apart h5 hu (by omega)).pow_right m)).mul_right
      ((apart h5 hv (by omega)).pow_right o)
    rw [isMultiplicative_sigma.map_mul_of_coprime (cc.pow_left 3).symm]
    apply dvd_mul_of_dvd_right
    rw [sigma_one_apply_prime_pow h5]
    decide
  right
  have dv : 3^4*5^4*31*p*r*s*t*u*v ∣ 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o :=
    Nat.mul_dvd_mul
      (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul
      ((dvd_refl (3^4 : ℕ))) (Nat.pow_dvd_pow 5 (by omega : 4 ≤ a))) (dvd_pow_self 31 (by omega : b ≠ 0))) (dvd_pow_self p (by omega : i ≠ 0))) (dvd_pow_self r (by omega : j ≠ 0))) (dvd_pow_self s (by omega : k ≠ 0))) (dvd_pow_self t (by omega : l ≠ 0))) (dvd_pow_self u (by omega : m ≠ 0))) (dvd_pow_self v (by omega : o ≠ 0))
  have pn : 0 < 3^4*5^a*31^b*p^i*r^j*s^k*t^l*u^m*v^o := by
    have := hp.pos
    have := hr.pos
    have := hs.pos
    have := ht.pos
    have := hu.pos
    have := hv.pos
    positivity
  have le := Nat.le_of_dvd pn dv
  have sz := lt_of_le_of_lt le hn
  have hsig := sixSig hp hr hs ht hu hv (by omega) lr ls lt lu lv 4
  have small : sigma 1 (3^4*5^4*31) = 121*781*32 := by
    rw [sigGrow h31 (by decide), isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (5^4)),
      sigma_one_apply_prime_pow h3,sigma_one_apply_prime_pow h5]
    decide
  have mx : 2*(3^4*5^4*31*p*r*s*t*u*v)+23 ≤ sigma 1 (3^4*5^4*31*p*r*s*t*u*v) := by
    rw [hsig,small,lp]
    rw [lp] at sz
    have h := spread (p := 444) (r := r) (s := s) (t := t) (u := u) (v := v) (w := 444) (by
      simp only [mul_assoc] at sz ⊢
      omega)
    have pos : 1 ≤ r*(s*(t*(u*v))) := by
      have := hr.pos
      have := hs.pos
      have := ht.pos
      have := hu.pos
      have := hv.pos
      exact Nat.mul_pos hr.pos (Nat.mul_pos hs.pos (Nat.mul_pos ht.pos (Nat.mul_pos hu.pos hv.pos)))
    simp only [mul_assoc] at h ⊢
    omega
  rcases le.eq_or_lt with he|he
  · rwa [← he]
  have hdef := hd _ (Nat.mem_properDivisors.mpr ⟨dv,he⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at mx
  omega

end OddWire

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H4_R1.H2 := by
  intro xs ys h _
  obtain ⟨hx,hy,hlen⟩ := h
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hx
  obtain ⟨⟨x0,z⟩,xs0,v0,⟨⟨x1,a⟩,xs1,v1,⟨⟨x2,b⟩,xs2,v2,⟨⟨x3,i⟩,xs3,v3,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hx
  dsimp only at v0 v1 v2 v3
  obtain ⟨h3,rfl,hz,eqz⟩ := v0
  have valz := eqz trivial
  subst z
  obtain ⟨h5,rfl,ha,_⟩ := v1
  obtain ⟨h23,rfl,hb,_⟩ := v2
  obtain ⟨hp,rfl,hi,_⟩ := v3
  obtain ⟨⟨r,j⟩,ys1,rfl,len1⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨s,k⟩,ys2,rfl,len2⟩ := List.length_eq_succ_iff.mp len1
  obtain ⟨⟨t,l⟩,ys3,rfl,len3⟩ := List.length_eq_succ_iff.mp len2
  obtain ⟨⟨u,m⟩,ys4,rfl,len4⟩ := List.length_eq_succ_iff.mp len3
  obtain ⟨⟨v,o⟩,ys5,rfl,len5⟩ := List.length_eq_succ_iff.mp len4
  rw [List.length_eq_zero_iff] at len5
  subst ys5
  dsimp only [List.foldr] at hy
  obtain ⟨er,_,hr,_,hj,es,_,hs,_,hk,et,_,ht,_,hl,eu,_,hu,_,hm,ev,_,hv,_,ho,_⟩ := hy
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  exact OddWire.closeCase hp hr hs ht hu hv
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ha hb hi hj hk hl hm ho

