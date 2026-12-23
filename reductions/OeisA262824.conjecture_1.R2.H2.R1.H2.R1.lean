import OMAReductions.R_OeisA262824_conjecture_1_R2_H2_R1

-- Credit: @Genbox
/-!
In the minor-arc estimate from BigBastid's reduction, replace the numerator
search by the distances to the two consecutive multiples of Q around b*j.
Negation interchanges the two open halves of the minor arcs, and the paired
waves are conjugate. Finally tabulate all three local factors exactly.
The two remaining estimates have no loss in the threshold.
-/
namespace OMA.R_OeisA262824_conjecture_1_R2_H2_R1_H2_R1

open Finset
open scoped Classical ComplexConjugate

-- The closest admissible numerators are the two integers bracketing b*j/Q.
private theorem outside {b j Q K : ℕ} (hj : j < Q) (hb : 0 < b) :
    (¬ ∃ a ≤ b, Nat.dist (b*j) (a*Q) ≤ K) ↔
      K < b*j%Q ∧ b*j%Q + K < Q := by
  let d := b*j/Q
  have hd : d < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < Q)).mpr
    (Nat.mul_lt_mul_of_pos_left hj hb)
  have he : d*Q + b*j%Q = b*j := by rw [Nat.mul_comm d]; exact Nat.div_add_mod _ _
  have hr := Nat.mod_lt (b*j) (by omega : 0 < Q)
  have hs : (d+1)*Q = d*Q + Q := Nat.succ_mul _ _
  unfold Nat.dist
  constructor
  · intro h
    have l : ¬ (b*j-d*Q + (d*Q-b*j) ≤ K) := fun e => h ⟨d,hd.le,e⟩
    have u : ¬ (b*j-(d+1)*Q + ((d+1)*Q-b*j) ≤ K) := fun e => h ⟨d+1,hd,e⟩
    omega
  · rintro ⟨l,u⟩ ⟨a,_,h⟩
    by_cases c : a ≤ d
    · have := Nat.mul_le_mul_right Q c
      omega
    · have := Nat.mul_le_mul_right Q (show d+1 ≤ a by omega)
      omega

private theorem foldMinor {Q : ℕ} [NeZero Q] (K : ℕ) (hk : 2 ≤ K)
    (wave : ZMod Q → ℂ) (symm : ∀ j, (wave (-j)).re = (wave j).re) :
    let major := (univ : Finset (ZMod Q)).filter (fun j =>
      ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K)
    let half := (univ : Finset (ZMod Q)).filter (fun j =>
      2*j.val < Q ∧ ∀ b ∈ Icc 1 K, K < b*j.val%Q ∧ b*j.val%Q + K < Q)
    (∑ j ∈ majorᶜ, wave j).re = 2 * ∑ j ∈ half, (wave j).re := by
  intro major half
  have mem (j : ZMod Q) : j ∈ majorᶜ ↔
      ∀ b ∈ Icc 1 K, K < b*j.val%Q ∧ b*j.val%Q + K < Q := by
    simp only [major, mem_compl, mem_filter, mem_univ, true_and, not_exists, not_and]
    exact forall_congr' fun b => forall_congr' fun hb => by
      simpa only [not_exists, not_and] using (outside (K:=K) j.val_lt (mem_Icc.mp hb).1)
  have flip (j : ZMod Q) (hj : j ∈ majorᶜ) :
      -j ∈ majorᶜ ∧ (-j).val = Q - j.val ∧ 2*j.val ≠ Q := by
    have ban : ¬ ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K := by
      simpa only [major, mem_compl, mem_filter, mem_univ, true_and] using hj
    have : NeZero j := ⟨fun e => ban ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, 0,
      by decide, by simp [e, Nat.dist]⟩⟩
    have neg := ZMod.val_neg_of_ne_zero j
    refine ⟨?_, neg, fun e => ban ⟨2, mem_Icc.mpr ⟨by decide,hk⟩, 1,
      by decide, by simp [e,Nat.dist]⟩⟩
    simp only [major, mem_compl, mem_filter, mem_univ, true_and]
    rintro ⟨b,hb,a,ha,near⟩
    apply ban
    refine ⟨b,hb,b-a,by omega,?_⟩
    rw [neg, Nat.mul_sub] at near
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right Q ha
    have := Nat.mul_le_mul_left b j.val_lt.le
    unfold Nat.dist at *
    omega
  let low (j : ZMod Q) := 2*j.val < Q
  have he : majorᶜ.filter low = half := by
    ext j
    simp only [mem_filter, mem, half, mem_univ, true_and, low, and_comm]
  have changeSide (j : ZMod Q) (h : j ∈ majorᶜ) : low (-j) ↔ ¬low j := by
    obtain ⟨_,e,t⟩ := flip j h
    have := j.val_lt
    unfold low
    omega
  have eq : (∑ j ∈ majorᶜ with low j, (wave j).re) =
      ∑ j ∈ majorᶜ with ¬low j, (wave j).re := by
    apply sum_bij (fun j _ => -j)
    · intro j h
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(flip j a).1,fun t => (changeSide j a).mp t b⟩
    · exact fun _ _ _ _ e => neg_injective e
    · intro j h
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact ⟨-j,mem_filter.mpr ⟨(flip j a).1,(changeSide j a).mpr b⟩,neg_neg j⟩
    · exact fun j _ => (symm j).symm
  rw [Complex.re_sum, ← sum_filter_add_sum_filter_not majorᶜ low, ← eq, he, two_mul]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem counts (m n : ℕ) (hm : m ∈ ({4,5} : Finset ℕ)) :
    let cnt (q m n : ℕ) :=
      ((Finset.univ : Finset (Fin q × Fin q × Fin q × Fin q)).filter fun x =>
        (x.1.val^2 + x.2.1.val^3 + 2*x.2.2.1.val^3 + m*x.2.2.2.val^3) % q = n % q).card
    (if m = 4 then 512 else [512,640,512,512,512,384,512,512].getD (n%8) 0) *
      [567,729,729,810,729,729,810,729,729].getD (n%9) 0 *
      (if m = 4 then [343,350,350,336,350,336,336] else [343,371,287,420,266,399,315]).getD (n%7) 0 =
      cnt 8 m n * cnt 9 m n * cnt 7 m n := by
  intro cnt
  have check : ∀ a ∈ ({4,5} : Finset ℕ),
      (∀ i : Fin 8, (if a = 4 then 512 else [512,640,512,512,512,384,512,512].getD i.val 0) = cnt 8 a i.val) ∧
      (∀ i : Fin 9, [567,729,729,810,729,729,810,729,729].getD i.val 0 = cnt 9 a i.val) ∧
      (∀ i : Fin 7, (if a = 4 then [343,350,350,336,350,336,336] else [343,371,287,420,266,399,315]).getD i.val 0 = cnt 7 a i.val) := by
    decide +kernel
  obtain ⟨e,f,g⟩ := check m hm
  have reduce (q : ℕ) : cnt q m (n%q) = cnt q m n := by simp only [cnt, Nat.mod_mod]
  have x := e ⟨n%8,Nat.mod_lt _ (by decide)⟩
  have y := f ⟨n%9,Nat.mod_lt _ (by decide)⟩
  have z := g ⟨n%7,Nat.mod_lt _ (by decide)⟩
  dsimp only at x y z
  rw [reduce] at x y z
  rw [x,y,z]

private theorem transfer (m n : ℕ) (hm : m ∈ ({4,5} : Finset ℕ)) :
  let k := Nat.clog 2 n
  let N := 2^k
  let Q := 8 * N
  let K := 32 * (k+1)
  let box (c d : ℕ) := (range (N+1)).filter (fun u => c*u^d ≤ N)
  let S (c d : ℕ) (j : ZMod Q) := ∑ u ∈ box c d,
    ZMod.stdAddChar (j * ((c*u^d : ℕ) : ZMod Q))
  let wave (j : ZMod Q) := S 1 2 j * S 1 3 j * S 2 3 j * S m 3 j *
    ZMod.stdAddChar (j * -(n : ZMod Q))
  let half := (univ : Finset (ZMod Q)).filter (fun j =>
    2*j.val < Q ∧ ∀ b ∈ Icc 1 K, K < b*j.val%Q ∧ b*j.val%Q + K < Q)
  let major := (univ : Finset (ZMod Q)).filter (fun j =>
    ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K)
    let cnt (q m n : ℕ) :=
      ((Finset.univ : Finset (Fin q × Fin q × Fin q × Fin q)).filter fun x =>
        (x.1.val^2 + x.2.1.val^3 + 2*x.2.2.1.val^3 + m*x.2.2.2.val^3) % q = n % q).card
  let mass : ℕ := (if m = 4 then 512 else [512,640,512,512,512,384,512,512].getD (n%8) 0) *
    [567,729,729,810,729,729,810,729,729].getD (n%9) 0 *
    (if m = 4 then [343,350,350,336,350,336,336] else [343,371,287,420,266,399,315]).getD (n%7) 0
  (2 * ∑ j ∈ half, (wave j).re ≥ -(Q * Real.sqrt n * mass / (7 * 504^3))) →
    (∑ j ∈ majorᶜ, wave j).re ≥
      -(Q * Real.sqrt n * (cnt 8 m n * cnt 9 m n * cnt 7 m n : ℕ) / (7 * 504^3)) := by
  intro k N Q K box S wave half major cnt mass
  have symS (c d : ℕ) (j : ZMod Q) : S c d (-j) = conj (S c d j) := by
    simp only [S, neg_mul, AddChar.map_neg_eq_conj, map_sum]
  have symW (j : ZMod Q) : (wave (-j)).re = (wave j).re := by
    have e : wave (-j) = conj (wave j) := by
      simp only [wave, symS, neg_mul, AddChar.map_neg_eq_conj, map_mul]
    rw [e, Complex.conj_re]
  have he : (∑ j ∈ majorᶜ, wave j).re = 2 * ∑ j ∈ half, (wave j).re :=
    foldMinor K (by unfold K; omega) wave symW
  have e : mass = cnt 8 m n * cnt 9 m n * cnt 7 m n := counts m n hm
  rw [he,e]
  exact id

def H1 : Prop := ∀ n : ℕ, 32768 < n →
  let k := Nat.clog 2 n
  let N := 2^k
  let Q := 8 * N
  let K := 32 * (k+1)
  let box (c d : ℕ) := (range (N+1)).filter (fun u => c*u^d ≤ N)
  let S (c d : ℕ) (j : ZMod Q) := ∑ u ∈ box c d,
    ZMod.stdAddChar (j * ((c*u^d : ℕ) : ZMod Q))
  let wave (j : ZMod Q) := S 1 2 j * S 1 3 j * S 2 3 j * S 4 3 j *
    ZMod.stdAddChar (j * -(n : ZMod Q))
  let half := (univ : Finset (ZMod Q)).filter (fun j =>
    2*j.val < Q ∧ ∀ b ∈ Icc 1 K, K < b*j.val%Q ∧ b*j.val%Q + K < Q)
  let mass : ℕ := 512 *
    [567,729,729,810,729,729,810,729,729].getD (n%9) 0 *
    [343,350,350,336,350,336,336].getD (n%7) 0
  2 * ∑ j ∈ half, (wave j).re ≥ -(Q * Real.sqrt n * mass / (7 * 504^3))

def H2 : Prop := ∀ n : ℕ, 32768 < n →
  let k := Nat.clog 2 n
  let N := 2^k
  let Q := 8 * N
  let K := 32 * (k+1)
  let box (c d : ℕ) := (range (N+1)).filter (fun u => c*u^d ≤ N)
  let S (c d : ℕ) (j : ZMod Q) := ∑ u ∈ box c d,
    ZMod.stdAddChar (j * ((c*u^d : ℕ) : ZMod Q))
  let wave (j : ZMod Q) := S 1 2 j * S 1 3 j * S 2 3 j * S 5 3 j *
    ZMod.stdAddChar (j * -(n : ZMod Q))
  let half := (univ : Finset (ZMod Q)).filter (fun j =>
    2*j.val < Q ∧ ∀ b ∈ Icc 1 K, K < b*j.val%Q ∧ b*j.val%Q + K < Q)
  let mass : ℕ := [512,640,512,512,512,384,512,512].getD (n%8) 0 *
    [567,729,729,810,729,729,810,729,729].getD (n%9) 0 *
    [343,371,287,420,266,399,315].getD (n%7) 0
  2 * ∑ j ∈ half, (wave j).re ≥ -(Q * Real.sqrt n * mass / (7 * 504^3))

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_1_R2_H2_R1.H2 := by
  intro four five m hm n hn
  have t := transfer m n hm
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact t (four n hn)
  · exact t (five n hn)

end OMA.R_OeisA262824_conjecture_1_R2_H2_R1_H2_R1
