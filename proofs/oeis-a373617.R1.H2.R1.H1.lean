import OMAReductions.R_oeis_a373617_R1_H2_R1

/-!
A finite residue cover for sums of a practical number and an ordinary 14-gonal number.
The parent reduction (PR 129109) supplies the practical-number lemmas and proves
surjectivity of the 14-gonal polynomial modulo any 2-3-smooth modulus. For each
interval we invert the polynomial once modulo 72g, where g is 2-3-smooth. Write
the resulting index as gw+r. A table indexed by w and the residue of r modulo five
chooses a divisor i of 72 and a shift j. The smaller index r+g(w mod i+ji) has the
required residue modulo 5gi. The numerical bounds in the table ensure that its
positive complement is a multiple of 5gi by a cofactor at most the divisor sum.
Each table entry is checked by the kernel.
-/


namespace PracticalTetradecagonal
open OMA.S_oeis_a373617

/-- An index with the required residue yields a practical complement throughout the divisor-sum window. -/
theorem window_of_index (a b n v : ℕ) (ha : 1 ≤ a) (h5 : 5 ≤ 2^a*3^b)
    (hm : polygonal v ≡ n [MOD 5*(2^a*3^b)]) (hl : polygonal v < n)
    (hu : n ≤ (5*(2^a*3^b))*(6*((2^(a+1))-1)*((3^(b+1)-1)/2))) :
    IsRepresentable n := by
  let t := 2^a*3^b
  have ht : 0 < t := by dsimp [t]; positivity
  have ht5 : 5 ≤ t := h5
  have hs : (∑ d ∈ (5*t).divisors, d) = 6*((2^(a+1))-1)*((3^(b+1)-1)/2) := by
    rw [show t = 2^a*3^b from rfl, five_sigma,
      Nat.geomSum_eq (by decide : 2 ≤ 2), Nat.geomSum_eq (by decide : 2 ≤ 3)]
    simp
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hl.le).mp hm
  change n - polygonal v = 5*t*q at hq
  have hsum : 5*t*q + polygonal v = n := by omega
  have hp : IsPractical t := practical_smooth a b ha
  have hdiv : t ≤ ∑ d ∈ t.divisors, d := Finset.single_le_sum (f := id)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have hbase : IsPractical (5*t) := by
    rw [Nat.mul_comm]
    exact practical_mul hp (by decide) (by omega)
  have hqpos : 0 < q := by
    by_contra! hz
    have : q = 0 := by omega
    simp [this] at hsum
    omega
  have upper : n ≤ (5*t)*(∑ d ∈ (5*t).divisors, d) := by rwa [hs]
  have hqle : q ≤ ∑ d ∈ (5*t).divisors, d :=
    Nat.le_of_mul_le_mul_left ((by omega : 5*t*q ≤ n).trans upper) (by positivity)
  exact ⟨5*t*q, v, practical_mul hbase hqpos (by omega), hsum⟩

end PracticalTetradecagonal
namespace PracticalTetradecagonal

open OMA.S_oeis_a373617

theorem lift_reduced_index (g i w r j n : ℕ)
    (cop : Nat.Coprime 5 (g*i))
    (root : polygonal (g*w+r) ≡ n [MOD g*i])
    (five : ((r%5+(g%5)*(w%i+j*i))%5)^2 % 5 = n%5) :
    polygonal (r+g*(w%i+j*i)) ≡ n [MOD 5*(g*i)] := by
  let z := w%i+j*i
  have hz : z ≡ w [MOD i] := Nat.add_mul_modulus_modEq_iff.mpr (Nat.mod_modEq w i)
  have same : r+g*z ≡ g*w+r [MOD g*i] := by
    simpa only [Nat.add_comm (g*w) r] using (hz.mul_left' g).add_left r
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    have h5 : (((r%5+(g%5)*z)%5)^2 : ℕ) ≡ n [MOD 5] := five
    have hcast := (ZMod.natCast_eq_natCast_iff ..).mpr h5
    simp only [Nat.cast_pow, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul] at hcast
    rw [cast_index, show (6:ZMod 5)=1 by decide, show (5:ZMod 5)=0 by decide,
      one_mul, sub_zero, ← pow_two]
    simpa only [z, Nat.cast_add, Nat.cast_mul] using hcast
  · apply Nat.ModEq.trans _ root
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    have eqcast := (ZMod.natCast_eq_natCast_iff ..).mpr same
    rw [cast_index, cast_index, eqcast]

end PracticalTetradecagonal
namespace PracticalTetradecagonal
open OMA.S_oeis_a373617

private def gridRule (A B L H c w r z : ℕ) : Bool :=
  let a := z/15
  let b := z/5%3
  let j := z%5
  let g := 2^A*3^B
  let i := 2^a*3^b
  let t := w%i+j*i
  decide (i ∣ 72 ∧ 1 ≤ A+a ∧ 5 ≤ g*i ∧
    6*(g*(t+1)-1)^2 < L ∧
    H ≤ (5*(g*i))*(6*(2^(A+a+1)-1)*((3^(B+b+1)-1)/2)) ∧
    ((r+(g%5)*t)%5)^2%5=c)

private def readGrid (rows : List ℕ) (w r : ℕ) : ℕ :=
  (rows.getD w 0 >>> (6*r))%64

private def windowTable (A B L H c : ℕ) (rows : List ℕ) : Prop :=
  ∀ w : Fin 72, ∀ r : Fin 5, gridRule A B L H c w.val r.val (readGrid rows w.val r.val) = true

private theorem grid_window (A B L H c n : ℕ) (rows : List ℕ)
    (table : windowTable A B L H c rows) (lo : L ≤ n) (hi : n ≤ H) (cn : n%5=c) :
    IsRepresentable n := by
  let g := 2^A*3^B
  have gp : 0<g := by dsimp [g]; positivity
  have shape : 2^(A+3)*3^(B+2)=g*72 := by dsimp [g]; rw [pow_add,pow_add]; ring
  obtain ⟨u,hu,hr⟩ := index_surjective (A+3) (B+2) n
  rw [shape] at hu hr
  let w := u/g
  let r := u%g
  have hw : w<72 := (Nat.div_lt_iff_lt_mul gp).mpr (by simpa [Nat.mul_comm] using hu)
  have hrg : r<g := Nat.mod_lt _ gp
  have ur : u=g*w+r := by exact (Nat.div_add_mod u g).symm
  let z := readGrid rows w (r%5)
  let a := z/15
  let b := z/5%3
  let j := z%5
  let i := 2^a*3^b
  let t := w%i+j*i
  have cert := table ⟨w,hw⟩ ⟨r%5,Nat.mod_lt _ (by decide)⟩
  change gridRule A B L H c w (r%5) z = true at cert
  simp only [gridRule,decide_eq_true_eq] at cert
  change i ∣ 72 ∧ 1 ≤ A+a ∧ 5 ≤ g*i ∧ 6*(g*(t+1)-1)^2<L ∧
    H ≤ (5*(g*i))*(6*(2^(A+a+1)-1)*((3^(B+b+1)-1)/2)) ∧
    ((r%5+(g%5)*t)%5)^2%5=c at cert
  obtain ⟨hdiv, ha, h5, hlow, hhigh, hres⟩ := cert
  have gshape : 2^(A+a)*3^(B+b)=g*i := by dsimp [g,i]; rw [pow_add,pow_add]; ring
  have cp : Nat.Coprime 5 (g*i) := by
    rw [← gshape]
    exact (show Nat.Coprime 5 2 by decide).pow_right _ |>.mul_right
      ((show Nat.Coprime 5 3 by decide).pow_right _)
  have md : g*i ∣ g*72 := Nat.mul_dvd_mul_left g hdiv
  have huu : polygonal (g*w+r) ≡ n [MOD g*i] := by rw [← ur]; exact hr.of_dvd md
  have hm := lift_reduced_index g i w r j n cp huu (hres.trans cn.symm)
  let v := r+g*t
  have hm' : polygonal v ≡ n [MOD 5*(2^(A+a)*3^(B+b))] := by rw [gshape]; exact hm
  have hv : v ≤ g*(t+1)-1 := by dsimp [v]; rw [Nat.mul_succ]; omega
  have hp : polygonal v < n := by
    rw [index_formula]
    have h := Nat.mul_le_mul_left v (Nat.sub_le (6*v) 5)
    have hs := Nat.pow_le_pow_left hv 2
    nlinarith only [h, hs, hlow,lo]
  exact window_of_index (A+a) (B+b) n v ha (by rw [gshape]; exact h5) hm' hp (by rw [gshape]; exact hi.trans hhigh)

end PracticalTetradecagonal
namespace PracticalTetradecagonal
open OMA.S_oeis_a373617
private def orbitRows0 : List ℕ := [
0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77,
0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8,
0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37,
0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8,
0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39,
0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77,
0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8,
0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37,
0x37e37e39, 0x37e39df8, 0x39df8df8, 0x38df8e77, 0x38e77e37, 0x37e37e39, 0x37e39df8, 0x39df8df8]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table0 : windowTable 1 2 100000001 145838880 1 orbitRows0 := by unfold windowTable; decide +kernel

private def orbitRows1 : List ℕ := [
0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0x2e2ca2ca, 0xab8b28b, 0xb2ae2ca, 0xa2cab8b,
0xb28b2af, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0x2d2ca2ca, 0xab4b28b, 0xb2ad2ca,
0xa2cab4b, 0xb28b2ad, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0x232ca2ca, 0xa8cb28b,
0xb2a42ca, 0xa2ca90b, 0xb28b2a4, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0x232ca2ca,
0xa8cb28b, 0xb2a32ca, 0xa2ca8cb, 0xb28b2a3, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c,
0x2d2ca2ca, 0xab4b28b, 0xb2ad2ca, 0xa2cab4b, 0xb28b2ad, 0xa30b28b, 0xb28c2ca, 0xa2ca30b,
0xb28b28c, 0x2f2ca2ca, 0xabcb28b, 0xb2af2ca, 0xa2cabcb, 0xb28b2af, 0xa30b28b, 0xb28c2ca,
0xa2ca30b, 0xb28b28c, 0x232ca2ca, 0xa8cb28b, 0xb2a42ca, 0xa2ca90b, 0xb28b2a4, 0xa30b28b,
0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0x232ca2ca, 0xa8cb28b, 0xb2a32ca, 0xa2ca8cb, 0xb28b2a3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table1 : windowTable 3 3 145838881 263347200 1 orbitRows1 := by unfold windowTable; decide +kernel

private def orbitRows2 : List ℕ := [
0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37,
0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8,
0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37,
0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78,
0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9,
0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37,
0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8,
0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37,
0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table2 : windowTable 0 3 263347201 318427200 1 orbitRows2 := by unfold windowTable; decide +kernel

private def orbitRows3 : List ℕ := [
0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28bb8a, 0xa2ee28b, 0xbb8a2ca, 0x2e28b28b,
0xa2ca2ef, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28bb4a, 0xa2ed28b, 0xbb4a2ca,
0x2d28b28b, 0xa2ca2ed, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b8ca, 0xa2e328b,
0xb90a2ca, 0x2428b28b, 0xa2ca2e4, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b8ca,
0xa2e328b, 0xb8ca2ca, 0x2328b28b, 0xa2ca2e3, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc,
0xb28bb4a, 0xa2ed28b, 0xbb4a2ca, 0x2d28b28b, 0xa2ca2ed, 0xa2cc28b, 0xb30a2ca, 0xc28b28b,
0xa2ca2cc, 0xb28bbca, 0xa2ef28b, 0xbbca2ca, 0x2f28b28b, 0xa2ca2ef, 0xa2cc28b, 0xb30a2ca,
0xc28b28b, 0xa2ca2cc, 0xb28b8ca, 0xa2e328b, 0xb90a2ca, 0x2428b28b, 0xa2ca2e4, 0xa2cc28b,
0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b8ca, 0xa2e328b, 0xb8ca2ca, 0x2328b28b, 0xa2ca2e3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table3 : windowTable 2 4 318427201 592764480 1 orbitRows3 := by unfold windowTable; decide +kernel

private def orbitRows4 : List ℕ := [
0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2cc28b, 0xb30a2ca, 0x2e28b28b,
0xa2ca2ef, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2cc28b, 0xb30a2ca,
0x2d28b28b, 0xa2ca2ed, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2cc28b,
0xb30a2ca, 0x2428b28b, 0xa2ca2e4, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a,
0xa2cc28b, 0xb30a2ca, 0x2328b28b, 0xa2ca2e3, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc,
0xb28b30a, 0xa2cc28b, 0xb30a2ca, 0x2d28b28b, 0xa2ca2ed, 0xa2cc28b, 0xb30a2ca, 0xc28b28b,
0xa2ca2cc, 0xb28b30a, 0xa2cc28b, 0xb30a2ca, 0x2f28b28b, 0xa2ca2ef, 0xa2cc28b, 0xb30a2ca,
0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2cc28b, 0xb30a2ca, 0x2428b28b, 0xa2ca2e4, 0xa2cc28b,
0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2cc28b, 0xb30a2ca, 0x2328b28b, 0xa2ca2e3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table4 : windowTable 7 1 592764481 754606080 1 orbitRows4 := by unfold windowTable; decide +kernel

private def orbitRows5 : List ℕ := [
0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xab8b28b, 0xb2ae2ca, 0xa2cab8b,
0xb28b2af, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xab4b28b, 0xb2ad2ca,
0xa2cab4b, 0xb28b2ad, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xa8cb28b,
0xb2a42ca, 0xa2ca90b, 0xb28b2a4, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca,
0xa8cb28b, 0xb2a32ca, 0xa2ca8cb, 0xb28b2a3, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c,
0xc2ca2ca, 0xab4b28b, 0xb2ad2ca, 0xa2cab4b, 0xb28b2ad, 0xa30b28b, 0xb28c2ca, 0xa2ca30b,
0xb28b28c, 0xc2ca2ca, 0xabcb28b, 0xb2af2ca, 0xa2cabcb, 0xb28b2af, 0xa30b28b, 0xb28c2ca,
0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xa8cb28b, 0xb2a42ca, 0xa2ca90b, 0xb28b2a4, 0xa30b28b,
0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xa8cb28b, 0xb2a32ca, 0xa2ca8cb, 0xb28b2a3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table5 : windowTable 1 5 754606081 1291204800 1 orbitRows5 := by unfold windowTable; decide +kernel

private def orbitRows6 : List ℕ := [
0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xa30b28b, 0xb28c2ca, 0xa2cab8b,
0xb28b2af, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xa30b28b, 0xb28c2ca,
0xa2cab4b, 0xb28b2ad, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xa30b28b,
0xb28c2ca, 0xa2ca90b, 0xb28b2a4, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca,
0xa30b28b, 0xb28c2ca, 0xa2ca8cb, 0xb28b2a3, 0xa30b28b, 0xb28c2ca, 0xa2ca30b, 0xb28b28c,
0xc2ca2ca, 0xa30b28b, 0xb28c2ca, 0xa2cab4b, 0xb28b2ad, 0xa30b28b, 0xb28c2ca, 0xa2ca30b,
0xb28b28c, 0xc2ca2ca, 0xa30b28b, 0xb28c2ca, 0xa2cabcb, 0xb28b2af, 0xa30b28b, 0xb28c2ca,
0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xa30b28b, 0xb28c2ca, 0xa2ca90b, 0xb28b2a4, 0xa30b28b,
0xb28c2ca, 0xa2ca30b, 0xb28b28c, 0xc2ca2ca, 0xa30b28b, 0xb28c2ca, 0xa2ca8cb, 0xb28b2a3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table6 : windowTable 6 2 1291204801 1838453760 1 orbitRows6 := by unfold windowTable; decide +kernel

private def orbitRows7 : List ℕ := [
0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37,
0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8,
0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37,
0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78,
0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9,
0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37,
0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8,
0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37,
0x38df8df9, 0x37e78df8, 0x37e37e78, 0x39e37e37, 0x38df9e37, 0x38df8df9, 0x37e78df8, 0x37e37e78]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table7 : windowTable 3 2 1838453761 2389875840 1 orbitRows7 := by unfold windowTable; decide +kernel

private def orbitRows8 : List ℕ := [
0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2ee28b, 0xbb8a2ca, 0x2e28b28b,
0xa2ca2ef, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2ed28b, 0xbb4a2ca,
0x2d28b28b, 0xa2ca2ed, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2e328b,
0xb90a2ca, 0x2428b28b, 0xa2ca2e4, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a,
0xa2e328b, 0xb8ca2ca, 0x2328b28b, 0xa2ca2e3, 0xa2cc28b, 0xb30a2ca, 0xc28b28b, 0xa2ca2cc,
0xb28b30a, 0xa2ed28b, 0xbb4a2ca, 0x2d28b28b, 0xa2ca2ed, 0xa2cc28b, 0xb30a2ca, 0xc28b28b,
0xa2ca2cc, 0xb28b30a, 0xa2ef28b, 0xbbca2ca, 0x2f28b28b, 0xa2ca2ef, 0xa2cc28b, 0xb30a2ca,
0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2e328b, 0xb90a2ca, 0x2428b28b, 0xa2ca2e4, 0xa2cc28b,
0xb30a2ca, 0xc28b28b, 0xa2ca2cc, 0xb28b30a, 0xa2e328b, 0xb8ca2ca, 0x2328b28b, 0xa2ca2e3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table8 : windowTable 5 3 2389875841 4238438400 1 orbitRows8 := by unfold windowTable; decide +kernel

private def orbitRows9 : List ℕ := [
0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2ae2cb,
0xb2ca2af, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a,
0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b,
0xc2cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca,
0xb28a30b, 0xc2cb28a, 0xa2a32cb, 0xb2ca2a3, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c,
0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb,
0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2af2cb, 0xb2ca2af, 0xb28a30b, 0xc2cb28a,
0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b,
0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2a32cb, 0xb2ca2a3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table9 : windowTable 1 4 100000001 143423460 4 orbitRows9 := by unfold windowTable; decide +kernel

private def orbitRows10 : List ℕ := [
0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2ae2cb,
0xb2ca2af, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a,
0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b,
0xc2cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca,
0xb28a30b, 0xc2cb28a, 0xa2a32cb, 0xb2ca2a3, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c,
0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb,
0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2af2cb, 0xb2ca2af, 0xb28a30b, 0xc2cb28a,
0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b,
0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2a32cb, 0xb2ca2a3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table10 : windowTable 6 1 143423461 188559360 4 orbitRows10 := by unfold windowTable; decide +kernel

private def orbitRows11 : List ℕ := [
0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37,
0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78,
0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7,
0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38,
0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9,
0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37,
0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78,
0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7,
0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table11 : windowTable 3 1 188559361 263347200 4 orbitRows11 := by unfold windowTable; decide +kernel

private def orbitRows12 : List ℕ := [
0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0x2e28a2cb, 0xa2cbb8a, 0xbb8a28b,
0xa28b2ef, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0x2d28a2cb, 0xa2cbb4a,
0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0x2328a2cb,
0xa2cb90a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a,
0x2328a2cb, 0xa2cb8ca, 0xb8ca28b, 0xa28b2e3, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc,
0xb2cc28a, 0x2d28a2cb, 0xa2cbb4a, 0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b,
0xa28b2cc, 0xb2cc28a, 0x2f28a2cb, 0xa2cbbca, 0xbbca28b, 0xa28b2ef, 0xc28a2cb, 0xa2cb30a,
0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0x2328a2cb, 0xa2cb90a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb,
0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0x2328a2cb, 0xa2cb8ca, 0xb8ca28b, 0xa28b2e3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table12 : windowTable 5 2 263347201 459164160 4 orbitRows12 := by unfold windowTable; decide +kernel

private def orbitRows13 : List ℕ := [
0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7,
0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38,
0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77,
0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8,
0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39,
0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7,
0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38,
0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77,
0x37df8e39, 0x39df7e38, 0x38e77df8, 0x38e39df7, 0x37e38e77, 0x37df8e39, 0x39df7e38, 0x38e77df8]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table13 : windowTable 2 2 459164161 592764480 4 orbitRows13 := by unfold windowTable; decide +kernel

private def orbitRows14 : List ℕ := [
0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28ab8b, 0x2e2cb28a, 0xa2ae2cb,
0xb2ca2af, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28ab4b, 0x2d2cb28a,
0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a8cb,
0x242cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca,
0xb28a8cb, 0x232cb28a, 0xa2a32cb, 0xb2ca2a3, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c,
0xa30b2ca, 0xb28ab4b, 0x2d2cb28a, 0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb,
0xb2ca28c, 0xa30b2ca, 0xb28abcb, 0x2f2cb28a, 0xa2af2cb, 0xb2ca2af, 0xb28a30b, 0xc2cb28a,
0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a8cb, 0x242cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b,
0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a8cb, 0x232cb28a, 0xa2a32cb, 0xb2ca2a3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table14 : windowTable 4 3 592764481 1057536000 4 orbitRows14 := by unfold windowTable; decide +kernel

private def orbitRows15 : List ℕ := [
0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37,
0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78,
0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7,
0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38,
0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9,
0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37,
0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78,
0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7,
0x38e37df9, 0x38df7e78, 0x37df9e38, 0x37e78e37, 0x39e38df7, 0x38e37df9, 0x38df7e78, 0x37df9e38]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table15 : windowTable 1 3 1057536001 1316165760 4 orbitRows15 := by unfold windowTable; decide +kernel

private def orbitRows16 : List ℕ := [
0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2ee28a, 0x2e28a2cb, 0xa2cbb8a, 0xbb8a28b,
0xa28b2ef, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2ed28a, 0x2d28a2cb, 0xa2cbb4a,
0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2e328a, 0x2328a2cb,
0xa2cb90a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2e328a,
0x2328a2cb, 0xa2cb8ca, 0xb8ca28b, 0xa28b2e3, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc,
0xb2ed28a, 0x2d28a2cb, 0xa2cbb4a, 0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b,
0xa28b2cc, 0xb2ef28a, 0x2f28a2cb, 0xa2cbbca, 0xbbca28b, 0xa28b2ef, 0xc28a2cb, 0xa2cb30a,
0xb30a28b, 0xa28b2cc, 0xb2e328a, 0x2328a2cb, 0xa2cb90a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb,
0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2e328a, 0x2328a2cb, 0xa2cb8ca, 0xb8ca28b, 0xa28b2e3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table16 : windowTable 3 4 1316165761 2389875840 4 orbitRows16 := by unfold windowTable; decide +kernel

private def orbitRows17 : List ℕ := [
0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xbb8a28b,
0xa28b2ef, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a,
0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb,
0xa2cb30a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a,
0xc28a2cb, 0xa2cb30a, 0xb8ca28b, 0xa28b2e3, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc,
0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b,
0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xbbca28b, 0xa28b2ef, 0xc28a2cb, 0xa2cb30a,
0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb,
0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xb8ca28b, 0xa28b2e3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table17 : windowTable 8 1 2389875841 3019161600 4 orbitRows17 := by unfold windowTable; decide +kernel

private def orbitRows18 : List ℕ := [
0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28ab8b, 0x2e2cb28a, 0xa2ae2cb,
0xb2ca2af, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28ab4b, 0x2d2cb28a,
0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a8cb,
0x242cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca,
0xb28a8cb, 0x232cb28a, 0xa2a32cb, 0xb2ca2a3, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c,
0xa30b2ca, 0xb28ab4b, 0x2d2cb28a, 0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb,
0xb2ca28c, 0xa30b2ca, 0xb28abcb, 0x2f2cb28a, 0xa2af2cb, 0xb2ca2af, 0xb28a30b, 0xc2cb28a,
0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a8cb, 0x242cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b,
0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a8cb, 0x232cb28a, 0xa2a32cb, 0xb2ca2a3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table18 : windowTable 2 5 3019161601 5349576960 4 orbitRows18 := by unfold windowTable; decide +kernel

private def orbitRows19 : List ℕ := [
0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2ae2cb,
0xb2ca2af, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a,
0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b,
0xc2cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca,
0xb28a30b, 0xc2cb28a, 0xa2a32cb, 0xb2ca2a3, 0xb28a30b, 0xc2cb28a, 0xa28c2cb, 0xb2ca28c,
0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2ad2cb, 0xb2ca2ad, 0xb28a30b, 0xc2cb28a, 0xa28c2cb,
0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2af2cb, 0xb2ca2af, 0xb28a30b, 0xc2cb28a,
0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2a42cb, 0xb2ca2a4, 0xb28a30b,
0xc2cb28a, 0xa28c2cb, 0xb2ca28c, 0xa30b2ca, 0xb28a30b, 0xc2cb28a, 0xa2a32cb, 0xb2ca2a3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table19 : windowTable 7 2 5349576961 7357409280 4 orbitRows19 := by unfold windowTable; decide +kernel

private def orbitRows20 : List ℕ := [
0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cbb8a, 0xbb8a28b,
0xa28b2ef, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cbb4a,
0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb,
0xa2cb90a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a,
0xc28a2cb, 0xa2cb8ca, 0xb8ca28b, 0xa28b2e3, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc,
0xb2cc28a, 0xc28a2cb, 0xa2cbb4a, 0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b,
0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cbbca, 0xbbca28b, 0xa28b2ef, 0xc28a2cb, 0xa2cb30a,
0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb90a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb,
0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb8ca, 0xb8ca28b, 0xa28b2e3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table20 : windowTable 1 6 7357409281 11622024180 4 orbitRows20 := by unfold windowTable; decide +kernel

private def orbitRows21 : List ℕ := [
0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xbb8a28b,
0xa28b2ef, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a,
0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb,
0xa2cb30a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a,
0xc28a2cb, 0xa2cb30a, 0xb8ca28b, 0xa28b2e3, 0xc28a2cb, 0xa2cb30a, 0xb30a28b, 0xa28b2cc,
0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xbb4a28b, 0xa28b2ed, 0xc28a2cb, 0xa2cb30a, 0xb30a28b,
0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xbbca28b, 0xa28b2ef, 0xc28a2cb, 0xa2cb30a,
0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xb90a28b, 0xa28b2e4, 0xc28a2cb,
0xa2cb30a, 0xb30a28b, 0xa28b2cc, 0xb2cc28a, 0xc28a2cb, 0xa2cb30a, 0xb8ca28b, 0xa28b2e3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem table21 : windowTable 6 3 11622024181 16970342400 4 orbitRows21 := by unfold windowTable; decide +kernel

private theorem coverFinite1 (n : ℕ) (low : 10^8<n) (top : n<3265173504) (hc : n%5=1) : IsRepresentable n := by
  by_cases h0 : n≤145838880
  · exact grid_window 1 2 100000001 145838880 1 n orbitRows0 table0 (by omega) h0 hc
  by_cases h1 : n≤263347200
  · exact grid_window 3 3 145838881 263347200 1 n orbitRows1 table1 (by omega) h1 hc
  by_cases h2 : n≤318427200
  · exact grid_window 0 3 263347201 318427200 1 n orbitRows2 table2 (by omega) h2 hc
  by_cases h3 : n≤592764480
  · exact grid_window 2 4 318427201 592764480 1 n orbitRows3 table3 (by omega) h3 hc
  by_cases h4 : n≤754606080
  · exact grid_window 7 1 592764481 754606080 1 n orbitRows4 table4 (by omega) h4 hc
  by_cases h5 : n≤1291204800
  · exact grid_window 1 5 754606081 1291204800 1 n orbitRows5 table5 (by omega) h5 hc
  by_cases h6 : n≤1838453760
  · exact grid_window 6 2 1291204801 1838453760 1 n orbitRows6 table6 (by omega) h6 hc
  by_cases h7 : n≤2389875840
  · exact grid_window 3 2 1838453761 2389875840 1 n orbitRows7 table7 (by omega) h7 hc
  exact grid_window 5 3 2389875841 4238438400 1 n orbitRows8 table8 (by omega) (by omega) hc
private theorem coverFinite4 (n : ℕ) (low : 10^8<n) (top : n<13060694016) (hc : n%5=4) : IsRepresentable n := by
  by_cases h0 : n≤143423460
  · exact grid_window 1 4 100000001 143423460 4 n orbitRows9 table9 (by omega) h0 hc
  by_cases h1 : n≤188559360
  · exact grid_window 6 1 143423461 188559360 4 n orbitRows10 table10 (by omega) h1 hc
  by_cases h2 : n≤263347200
  · exact grid_window 3 1 188559361 263347200 4 n orbitRows11 table11 (by omega) h2 hc
  by_cases h3 : n≤459164160
  · exact grid_window 5 2 263347201 459164160 4 n orbitRows12 table12 (by omega) h3 hc
  by_cases h4 : n≤592764480
  · exact grid_window 2 2 459164161 592764480 4 n orbitRows13 table13 (by omega) h4 hc
  by_cases h5 : n≤1057536000
  · exact grid_window 4 3 592764481 1057536000 4 n orbitRows14 table14 (by omega) h5 hc
  by_cases h6 : n≤1316165760
  · exact grid_window 1 3 1057536001 1316165760 4 n orbitRows15 table15 (by omega) h6 hc
  by_cases h7 : n≤2389875840
  · exact grid_window 3 4 1316165761 2389875840 4 n orbitRows16 table16 (by omega) h7 hc
  by_cases h8 : n≤3019161600
  · exact grid_window 8 1 2389875841 3019161600 4 n orbitRows17 table17 (by omega) h8 hc
  by_cases h9 : n≤5349576960
  · exact grid_window 2 5 3019161601 5349576960 4 n orbitRows18 table18 (by omega) h9 hc
  by_cases h10 : n≤7357409280
  · exact grid_window 7 2 5349576961 7357409280 4 n orbitRows19 table19 (by omega) h10 hc
  by_cases h11 : n≤11622024180
  · exact grid_window 1 6 7357409281 11622024180 4 n orbitRows20 table20 (by omega) h11 hc
  exact grid_window 6 3 11622024181 16970342400 4 n orbitRows21 table21 (by omega) (by omega) hc
end PracticalTetradecagonal

theorem OMA.solution : OMA.R_oeis_a373617_R1_H2_R1.H1 := by
  intro n hlo h
  rcases h with ⟨hc,hu⟩|⟨hc,hu⟩
  · exact PracticalTetradecagonal.coverFinite4 n hlo hu hc
  · exact PracticalTetradecagonal.coverFinite1 n hlo hu hc
