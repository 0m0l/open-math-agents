import OMAReductions.R_Erdos883_erdos_883_parts_i_R3
import Mathlib

-- Step Erdos883.erdos_883.parts.i.R3.H1 (finite range n < 32)
-- Credit: @YevhenDiachenko0
-- Proof: the ring hypothesis forces a hole v in D = multiples of 2 or 3; the blocked hypothesis then
-- forces every element of A outside D into {5, 7, 11, 13, 25} and every hole into an explicit set V(C).
-- The remaining 2178 configurations (n, k, C, H) are checked by the kernel against 179 explicit
-- candidate cycles (found by a computer search). Uses D_card from the parent reduction (@MBimrose).

namespace OMA.P_Erdos883R3H1

def U : List ℕ := [5, 7, 11, 13, 25]

def inD (n x : ℕ) : Bool := 1 ≤ x && x ≤ n && (x % 2 == 0 || x % 3 == 0)

def Dl (n : ℕ) : List ℕ := (List.range' 1 n).filter (inD n)

def zs (n u : ℕ) : List ℕ := (List.range' 1 n).filter (fun z => z != u && Nat.gcd u z != 1)

def Vl (n : ℕ) (C : List ℕ) : List ℕ :=
  (Dl n).filter (fun v => C.all (fun u => (zs n u).any (fun z => Nat.gcd v z == 1)))

def okCyc (n : ℕ) (H C l : List ℕ) : Bool :=
  l.all (fun x => (inD n x && !(H.elem x)) || C.elem x)

def cands3 : List (List ℕ) := [[3,14,15,4,5,21,20],
    [2,7,15,8,9,20,21],
    [2,15,4,11,8,25,21],
    [2,15,14,9,5,6,25],
    [2,13,27,14,15,8,21],
    [3,8,13,4,15,14,11],
    [2,7,8,5,21,16,15],
    [3,4,9,7,22,21,10],
    [2,5,9,8,11,4,15],
    [2,3,4,15,8,27,25],
    [2,7,3,14,15,4,21],
    [5,7,10,9,8,15,14],
    [2,9,10,27,11,12,13],
    [2,3,13,16,15,4,9],
    [2,5,4,11,15,8,25],
    [2,11,7,4,21,8,13],
    [3,16,15,4,9,8,25],
    [2,5,8,3,10,7,15],
    [2,15,4,13,9,10,21],
    [2,5,13,6,25,4,15],
    [2,3,4,25,21,10,13],
    [2,11,21,4,3,8,13],
    [2,9,25,14,13,6,11],
    [4,11,12,5,8,13,21],
    [2,13,10,7,6,25,21]]

def cands4 : List (List ℕ) := [[3,7,6,5,14,15,8,21,10],
    [2,9,14,5,12,25,21,4,15],
    [2,15,16,21,10,9,7,6,25],
    [3,4,5,6,25,21,22,15,16],
    [4,5,6,7,15,16,21,22,9],
    [2,13,4,15,14,11,6,5,21],
    [2,7,4,11,15,14,27,22,21],
    [2,15,14,3,4,7,6,25,21],
    [2,3,10,9,25,6,5,8,15],
    [2,3,4,15,11,8,13,16,9],
    [2,15,4,11,13,10,21,8,25],
    [2,3,5,8,27,14,13,4,15],
    [2,5,27,14,11,16,15,4,9],
    [2,13,4,9,25,8,15,16,27],
    [2,3,25,6,11,4,27,8,15],
    [2,7,15,8,13,16,27,10,21],
    [2,3,10,11,21,8,9,4,7],
    [2,5,16,25,21,8,15,4,7],
    [2,5,4,13,8,11,15,22,25],
    [2,3,10,9,4,15,16,13,21],
    [2,11,6,13,27,4,3,10,21],
    [2,5,12,11,3,4,15,8,21],
    [2,15,11,4,21,8,9,14,25],
    [2,7,8,9,16,11,4,13,21],
    [2,5,13,10,27,4,21,8,15],
    [2,7,8,15,4,3,10,11,21],
    [3,8,9,20,21,25,6,7,10],
    [2,15,4,11,8,5,6,25,21],
    [2,9,14,13,11,8,21,4,15],
    [2,7,12,13,3,4,21,8,9],
    [2,3,4,13,6,25,21,8,15],
    [2,9,8,11,6,5,3,4,15],
    [2,7,8,21,11,4,9,14,15],
    [2,11,8,5,9,4,15,16,21],
    [2,5,8,15,11,16,21,4,7],
    [2,11,5,4,9,8,15,16,25],
    [2,3,8,15,4,21,22,25,11],
    [2,3,8,15,16,9,4,25,11],
    [2,7,4,25,16,11,21,8,15],
    [2,11,15,4,3,14,5,12,25],
    [2,11,10,9,4,5,6,13,15],
    [2,5,9,4,15,8,25,12,13],
    [2,3,4,7,6,11,8,13,21],
    [2,5,4,13,6,25,21,8,15],
    [2,3,4,9,13,6,25,14,15],
    [2,7,4,13,8,15,26,21,25],
    [2,3,4,21,13,6,7,8,15],
    [2,9,8,15,4,13,6,25,21],
    [2,5,4,3,10,13,15,16,25],
    [2,9,14,3,4,5,8,15,13],
    [2,13,6,5,4,21,8,7,15],
    [2,9,4,13,15,8,25,6,11],
    [2,13,8,3,11,10,21,4,15],
    [2,7,4,9,13,10,21,8,15],
    [4,5,9,10,21,8,13,14,15],
    [2,3,8,5,4,21,10,13,15],
    [2,3,4,13,11,6,5,8,15],
    [2,3,20,21,8,9,13,4,11],
    [2,7,6,11,8,15,22,13,21],
    [2,15,8,3,10,13,11,4,25]]

def cands5 : List (List ℕ) := [[2,5,4,25,21,20,9,10,3,14,15],
    [4,5,14,15,8,9,10,21,20,7,27],
    [2,3,8,7,6,25,21,16,27,14,15],
    [3,10,9,26,21,20,27,22,7,5,14],
    [3,4,9,10,7,6,25,21,16,15,14],
    [3,4,5,6,25,27,10,21,16,15,14],
    [2,5,16,7,10,21,25,8,9,14,15],
    [2,5,6,25,3,8,9,16,15,28,27],
    [2,3,4,7,15,22,27,14,25,8,21],
    [2,5,9,4,27,10,21,16,25,14,15],
    [2,5,4,9,8,11,15,16,21,20,27],
    [2,15,14,9,11,8,7,4,21,20,27],
    [3,8,15,4,7,6,5,27,16,21,10],
    [2,3,4,5,6,11,16,15,8,25,27],
    [2,5,6,11,15,8,27,10,9,4,13],
    [2,3,10,13,21,16,9,8,5,4,15],
    [2,15,4,11,8,5,14,13,6,25,27],
    [2,5,6,13,3,10,27,4,15,8,25],
    [2,3,11,16,15,8,27,4,13,12,25],
    [2,5,6,25,27,10,21,22,15,4,13],
    [2,3,5,4,9,8,15,14,11,12,13],
    [2,13,12,25,27,10,21,8,11,14,15],
    [3,4,7,12,5,21,26,15,16,25,8],
    [2,15,4,3,8,5,14,27,13,10,21],
    [2,3,14,9,4,7,13,10,21,8,15],
    [2,3,4,9,16,11,15,8,25,6,13],
    [2,3,8,25,22,21,16,15,7,4,13],
    [2,3,5,6,7,8,9,10,21,16,15],
    [2,13,12,25,3,10,11,8,5,4,15],
    [2,3,4,5,6,11,8,13,15,16,21],
    [2,13,4,15,7,24,25,8,21,16,27],
    [2,9,4,11,6,13,15,8,21,10,27],
    [2,3,4,13,8,15,14,9,20,21,25],
    [2,11,4,7,8,3,16,21,10,13,15],
    [2,5,6,7,4,15,8,11,21,16,27],
    [2,3,7,4,5,6,13,16,21,8,15],
    [2,9,10,27,13,6,11,4,7,8,21],
    [2,3,8,21,10,27,4,9,13,6,11],
    [2,3,16,15,14,27,7,8,21,4,11],
    [2,9,4,11,10,21,16,15,7,6,13],
    [2,7,10,3,8,11,6,25,21,4,15],
    [2,3,4,15,22,25,6,13,27,8,9],
    [2,9,14,27,25,16,21,10,13,4,15],
    [2,15,4,11,16,3,10,21,20,27,25],
    [2,5,4,9,8,15,16,21,13,10,7],
    [2,9,4,27,28,15,14,3,13,16,11],
    [2,15,14,9,25,6,11,10,27,8,21],
    [2,11,6,7,16,15,8,27,25,4,21],
    [2,5,7,4,21,10,13,20,27,8,15],
    [2,5,12,11,15,4,7,6,25,26,21],
    [2,5,12,13,15,8,27,16,21,4,9],
    [2,9,4,7,8,25,21,16,15,14,27],
    [2,5,14,11,6,25,27,22,15,4,9],
    [2,5,6,11,15,8,21,16,3,4,9],
    [2,9,16,15,8,27,25,6,11,4,13],
    [2,5,3,4,9,10,27,14,15,8,13],
    [2,3,8,9,11,12,25,4,27,14,15],
    [2,3,8,15,4,25,21,10,13,14,11],
    [2,3,4,7,6,13,15,8,21,10,27],
    [3,10,9,7,4,11,26,21,8,13,20],
    [2,7,12,13,15,8,21,4,27,10,9],
    [2,3,8,15,4,27,10,21,13,6,11],
    [2,9,14,15,8,25,16,21,5,4,11],
    [2,5,4,13,7,12,25,22,21,8,15],
    [2,11,8,15,16,9,10,21,25,4,13],
    [2,11,10,7,5,4,9,14,15,22,21],
    [2,3,4,7,6,11,9,8,15,16,21],
    [2,11,10,21,4,5,12,25,27,8,15],
    [2,5,8,15,22,21,4,13,9,10,11],
    [2,5,4,11,6,13,15,8,21,10,27],
    [2,11,3,8,7,10,27,4,13,22,21],
    [2,3,8,27,4,21,10,9,7,6,13],
    [2,3,16,21,13,8,15,4,11,10,9],
    [2,3,8,11,4,5,9,10,27,14,15],
    [2,3,14,15,8,27,4,21,11,6,5],
    [2,7,4,11,6,25,21,8,15,14,9],
    [2,3,4,9,8,21,11,6,25,26,15],
    [2,13,10,21,11,4,7,8,15,16,27],
    [2,5,3,16,25,4,15,14,11,8,9],
    [2,9,4,13,12,5,6,25,21,8,15],
    [2,5,4,9,10,27,14,25,8,15,13],
    [2,3,4,27,16,15,13,8,11,6,5],
    [2,3,5,4,21,16,25,14,13,8,15],
    [2,5,11,18,25,8,13,10,21,4,15],
    [2,3,8,25,6,13,15,4,21,16,27],
    [2,11,20,9,5,4,13,6,25,16,15],
    [2,3,4,5,6,7,8,11,15,16,21],
    [2,7,4,13,10,21,8,9,25,22,15],
    [2,15,14,27,8,21,5,6,7,4,25],
    [2,7,4,21,8,13,12,11,25,14,15],
    [2,9,4,3,7,6,11,8,21,16,27],
    [2,3,4,15,8,5,14,9,22,25,13],
    [2,3,10,11,6,5,16,15,8,25,21],
    [2,7,4,5,13,10,11,8,15,26,21]]

def cands (k : ℕ) : List (List ℕ) :=
  if k = 3 then cands3 else if k = 4 then cands4 else if k = 5 then cands5 else []

def checkAll (k : ℕ) : Bool :=
  (List.range' 18 14).all fun n =>
    !(6 * k ≤ n) || ((U.filter (· ≤ n)).sublists.all fun C =>
      !(2 ≤ C.length) || ((Vl n C).sublistsLen (C.length - 1)).all fun H =>
        (cands k).any (okCyc n H C))

theorem check3 : checkAll 3 = true := by decide +kernel
theorem check4 : checkAll 4 = true := by decide +kernel
theorem check5 : checkAll 5 = true := by decide +kernel


def validCyc (k : ℕ) (l : List ℕ) : Bool :=
  l.length == 2 * k + 1 &&
  (List.range (2 * k + 1)).all (fun i => Nat.gcd (l.getD i 0) (l.getD ((i + 1) % (2 * k + 1)) 0) == 1) &&
  (List.range (2 * k + 1)).all (fun i => (List.range (2 * k + 1)).all (fun j => i == j || l.getD i 0 != l.getD j 0))

theorem valid3 : (cands 3).all (validCyc 3) = true := by decide +kernel
theorem valid4 : (cands 4).all (validCyc 4) = true := by decide +kernel
theorem valid5 : (cands 5).all (validCyc 5) = true := by decide +kernel

def keyB : Bool := (List.range 32).all fun u => (List.range 32).all fun z =>
  !(1 ≤ u && 1 ≤ z && u % 2 != 0 && u % 3 != 0 && z != u && Nat.gcd u z != 1) || U.elem u

theorem keyB_true : keyB = true := by decide +kernel

theorem key (u z : ℕ) (hu : u < 32) (hz : z < 32) (hu1 : 1 ≤ u) (hz1 : 1 ≤ z)
    (h2 : ¬ 2 ∣ u) (h3 : ¬ 3 ∣ u) (hzu : z ≠ u) (hg : ¬ Nat.Coprime u z) : u ∈ U := by
  have h := keyB_true
  unfold keyB at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h u hu z hz
  have h2' : u % 2 ≠ 0 := fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
  have h3' : u % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
  have hg' : Nat.gcd u z ≠ 1 := hg
  simp [h2', h3', hzu, hg', hu1, hz1] at this
  exact this

theorem checkAll_sound (k n : ℕ) (hk : checkAll k = true) (hn1 : 18 ≤ n) (hn2 : n < 32)
    (h6 : 6 * k ≤ n) (C : List ℕ) (hC : C ∈ (U.filter (· ≤ n)).sublists) (hC2 : 2 ≤ C.length)
    (H : List ℕ) (hH : H ∈ (Vl n C).sublistsLen (C.length - 1)) :
    ∃ l ∈ cands k, okCyc n H C l = true := by
  unfold checkAll at hk
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le] at hk
  have hn : n ∈ List.range' 18 14 := List.mem_range'_1.2 (by omega)
  rcases hk n hn with h | h
  · omega
  · rcases h C hC with h' | h'
    · exact absurd hC2 (not_le.2 h')
    · exact h' H hH

theorem valid_sound (k : ℕ) (hk : 3 ≤ k ∧ k ≤ 5) (l : List ℕ) (hl : l ∈ cands k) :
    l.length = 2 * k + 1 ∧
    (∀ i < 2 * k + 1, Nat.gcd (l.getD i 0) (l.getD ((i + 1) % (2 * k + 1)) 0) = 1) ∧
    (∀ i < 2 * k + 1, ∀ j < 2 * k + 1, l.getD i 0 = l.getD j 0 → i = j) := by
  have hv : validCyc k l = true := by
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl
    · exact List.all_eq_true.1 valid3 l hl
    · exact List.all_eq_true.1 valid4 l hl
    · exact List.all_eq_true.1 valid5 l hl
  unfold validCyc at hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hv
  obtain ⟨⟨h1, h2⟩, h3⟩ := hv
  refine ⟨h1, h2, fun i hi j hj hij => ?_⟩
  rcases h3 i hi j hj with h | h
  · exact h
  · exact absurd hij h


theorem U_props : ∀ u ∈ U, ¬ (2 ∣ u ∨ 3 ∣ u) := by decide

theorem U_nodup : U.Nodup := by decide

theorem solution
    (Dcard : ∀ n, ((Finset.Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = n/2 + n/3 - n/6) :
    OMA.R_Erdos883_erdos_883_parts_i_R3.H1 := by
  intro n hn32 A hA hcard k hk3 h6k hring hblock
  have hn18 : 18 ≤ n := by omega
  have hk5 : k ≤ 5 := by omega
  have hDc := Dcard n
  set D := (Finset.Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v) with hD
  have memD : ∀ x, x ∈ D ↔ 1 ≤ x ∧ x ≤ n ∧ (2 ∣ x ∨ 3 ∣ x) := by
    intro x
    simp only [hD, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  obtain ⟨v0, hv0D, hv0A⟩ : ∃ v ∈ D, v ∉ A := by
    by_contra hno
    push Not at hno
    apply hring
    refine ⟨hno 2 ((memD 2).2 (by omega)), fun i hi => hno _ ((memD _).2 (by omega)),
      fun i hi => hno _ ((memD _).2 ?_)⟩
    split_ifs <;> omega
  have hout : ∀ u ∈ A, u ∉ D → u ∈ U := by
    intro u hu huD
    have hu' := Finset.mem_Icc.1 (hA hu)
    have hnd : ¬ (2 ∣ u ∨ 3 ∣ u) := fun h => huD ((memD u).2 ⟨hu'.1, hu'.2, h⟩)
    obtain ⟨z, hzA, hzu, -, hzc⟩ := hblock u hu hnd v0 hv0D hv0A
    have hz' := Finset.mem_Icc.1 (hA hzA)
    exact key u z (by omega) (by omega) hu'.1 hz'.1 (fun h => hnd (Or.inl h))
      (fun h => hnd (Or.inr h)) hzu hzc
  set Cl : List ℕ := (U.filter (· ≤ n)).filter (fun u => decide (u ∈ A)) with hCl
  have memCl : ∀ u, u ∈ Cl ↔ u ∈ A ∧ u ∉ D := by
    intro u
    constructor
    · intro h
      simp only [hCl, List.mem_filter, decide_eq_true_eq] at h
      obtain ⟨⟨hU, -⟩, hA'⟩ := h
      exact ⟨hA', fun hD' => U_props u hU ((memD u).1 hD').2.2⟩
    · rintro ⟨hA', hD'⟩
      have hU := hout u hA' hD'
      have hle := (Finset.mem_Icc.1 (hA hA')).2
      simp only [hCl, List.mem_filter, decide_eq_true_eq]
      exact ⟨⟨hU, hle⟩, hA'⟩
  have Cl_nodup : Cl.Nodup := (U_nodup.filter _).filter _
  have hV : ∀ v ∈ D, v ∉ A → v ∈ Vl n Cl := by
    intro v hvD hvA
    obtain ⟨hv1, hvn, hv23⟩ := (memD v).1 hvD
    unfold Vl
    rw [List.mem_filter]
    constructor
    · unfold Dl
      rw [List.mem_filter]
      refine ⟨List.mem_range'_1.2 ⟨hv1, by omega⟩, ?_⟩
      unfold inD
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
      omega
    · rw [List.all_eq_true]
      intro u hu
      obtain ⟨huA, huD⟩ := (memCl u).1 hu
      have hu' := Finset.mem_Icc.1 (hA huA)
      have hnd : ¬ (2 ∣ u ∨ 3 ∣ u) := fun h => huD ((memD u).2 ⟨hu'.1, hu'.2, h⟩)
      obtain ⟨z, hzA, hzu, hvz, hzc⟩ := hblock u huA hnd v hvD hvA
      have hz' := Finset.mem_Icc.1 (hA hzA)
      rw [List.any_eq_true]
      refine ⟨z, ?_, beq_iff_eq.2 hvz⟩
      unfold zs
      rw [List.mem_filter]
      refine ⟨List.mem_range'_1.2 ⟨hz'.1, by omega⟩, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hzu, hzc⟩
  set Hl : List ℕ := (Vl n Cl).filter (fun v => decide (v ∉ A)) with hHl
  have memHl : ∀ v, v ∈ Hl ↔ v ∈ D ∧ v ∉ A := by
    intro v
    simp only [hHl, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hvA⟩
      refine ⟨?_, hvA⟩
      unfold Vl at hv
      rw [List.mem_filter] at hv
      have h0 := hv.1
      unfold Dl at h0
      rw [List.mem_filter] at h0
      have h1 := List.mem_range'_1.1 h0.1
      have h2 := h0.2
      unfold inD at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h2
      exact (memD v).2 ⟨by omega, by omega, by omega⟩
    · rintro ⟨hvD, hvA⟩
      exact ⟨hV v hvD hvA, hvA⟩
  have Hl_nodup : Hl.Nodup := (((List.nodup_range' (s := 1) (n := n)).filter _).filter _).filter _
  have hClc : Cl.length = (A \ D).card := by
    rw [← List.toFinset_card_of_nodup Cl_nodup]
    congr 1
    ext u
    simp only [List.mem_toFinset, memCl, Finset.mem_sdiff]
  have hHlc : Hl.length = (D \ A).card := by
    rw [← List.toFinset_card_of_nodup Hl_nodup]
    congr 1
    ext u
    simp only [List.mem_toFinset, memHl, Finset.mem_sdiff]
  have e1 := Finset.card_sdiff_add_card_inter A D
  have e2 := Finset.card_sdiff_add_card_inter D A
  rw [Finset.inter_comm] at e2
  have hpos : 0 < (D \ A).card := Finset.card_pos.2 ⟨v0, Finset.mem_sdiff.2 ⟨hv0D, hv0A⟩⟩
  have hClmem : Cl ∈ (U.filter (· ≤ n)).sublists := List.mem_sublists.2 (List.filter_sublist)
  have hHlmem : Hl ∈ (Vl n Cl).sublistsLen (Cl.length - 1) :=
    List.mem_sublistsLen.2 ⟨List.filter_sublist, by omega⟩
  have hk' : checkAll k = true := by
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl
    · exact check3
    · exact check4
    · exact check5
  obtain ⟨l, hl, hok⟩ := checkAll_sound k n hk' hn18 hn32 h6k Cl hClmem (by omega) Hl hHlmem
  obtain ⟨hlen, hcop, hinj⟩ := valid_sound k ⟨hk3, hk5⟩ l hl
  have hlA : ∀ x ∈ l, x ∈ A := by
    intro x hx
    unfold okCyc at hok
    rw [List.all_eq_true] at hok
    have hx' := hok x hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hx'
    rcases hx' with ⟨hxD, hxH⟩ | hxC
    · by_contra hxA
      unfold inD at hxD
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hxD
      have hxD' : x ∈ D := (memD x).2 ⟨by omega, by omega, by omega⟩
      have hxin : x ∈ Hl := (memHl x).2 ⟨hxD', hxA⟩
      have : Hl.elem x = true := by simpa [List.elem_eq_mem] using hxin
      rw [this] at hxH
      exact Bool.noConfusion hxH
    · have hxin : x ∈ Cl := by simpa [List.elem_eq_mem] using hxC
      exact ((memCl x).1 hxin).1
  refine ⟨fun i => l.getD i.val 0, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hinj i.val i.isLt j.val j.isLt hij)
  · intro i
    apply hlA
    have hi : i.val < l.length := by rw [hlen]; exact i.isLt
    show l.getD i.val 0 ∈ l
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  · intro i j hij
    have h := hcop i.val i.isLt
    rw [hij] at h
    exact h

end OMA.P_Erdos883R3H1

theorem OMA.solution : OMA.R_Erdos883_erdos_883_parts_i_R3.H1 :=
  OMA.P_Erdos883R3H1.solution OMA.R_Erdos883_erdos_883_parts_i_R3.FewHoles.D_card
