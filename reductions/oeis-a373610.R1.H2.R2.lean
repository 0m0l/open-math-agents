import OMAReductions.R_oeis_a373610_R1
import Mathlib

/-!
Practical moduli of the form 2 times a power of 3 times a power of 5
give practical-plus-octagonal representations when the octagonal residue
and its quotient meet explicit size bounds.

For moduli of the form 2 times a power of 3, the octagonal polynomial
permutes all residues. This proves a distinct representation witness for
half the integers in the interval from the square of the modulus to
twice its square.
-/

namespace OMA.R_oeis_a373610_R1_H2_R2
open Finset OMA.S_oeis_a373610

private abbrev oct (k : ℕ) : ℕ := k*(3*k-2)

private abbrev DoubleCover (m : ℕ) : Prop :=
  ∀ t < 2*m, ∃ s ⊆ m.divisors, ∑ d ∈ s,d=t

private theorem power_cover (a : ℕ) : DoubleCover (2^a) := by
  intro t ht
  let s := t.bitIndices.toFinset.image (fun j => 2^j)
  refine ⟨s,?_,?_⟩
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    have mid := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)
    have endp : 2^j < 2^(a+1) := mid.trans_lt (by simpa [pow_succ,mul_comm] using ht)
    have idx := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp endp
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 (by omega),by positivity⟩
  · rw [show s = t.bitIndices.toFinset.image (fun j => 2^j) from rfl,
      Finset.sum_image (Nat.pow_right_injective (by decide : 2 ≤ 2)).injOn]
    exact Finset.sum_toFinset_bitIndices_two_pow t

private theorem multiply_cover {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (bound : j ≤ 2 * m)
    (cover : DoubleCover m) : DoubleCover (m*j) := by
  intro t ht
  have qSmall : t/j<2*m := (Nat.div_lt_iff_lt_mul hj).mpr (by simpa [mul_assoc] using ht)
  have rSmall : t%j<2*m := (Nat.mod_lt t hj).trans_le bound
  obtain ⟨Q,subQ,sumQ⟩ := cover _ qSmall
  obtain ⟨R,subR,sumR⟩ := cover _ rSmall
  let T := Q.image (j * ·)
  have disj : Disjoint R T := by
    rw [Finset.disjoint_left]
    intro x rx tx
    obtain ⟨d, dq, same⟩ := mem_image.mp tx
    have ld : 1≤d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (subQ dq)).1 hm
    have big := Nat.mul_le_mul_left j ld
    have small : x≤t%j := sumR ▸ Finset.single_le_sum (f:=fun x : ℕ => x) (fun _ _ => Nat.zero_le _) rx
    have modLt := Nat.mod_lt t hj
    omega
  have sumT : ∑ x ∈ T,x = j * (t/j) := by
    unfold T
    rw [Finset.sum_image,←Finset.mul_sum,sumQ]
    intro x _ y _ same
    exact Nat.eq_of_mul_eq_mul_left hj same
  refine ⟨R∪T,?_,?_⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by positivity⟩
    rcases mem_union.mp hx with hr | ht
    · exact (Nat.mem_divisors.mp (subR hr)).1.trans (dvd_mul_right _ _)
    · obtain ⟨d, dq, rfl⟩ := mem_image.mp ht
      rw [Nat.mul_comm m j]
      exact Nat.mul_dvd_mul_left j (Nat.mem_divisors.mp (subQ dq)).1
  · rw [sum_union disj,sumR,sumT]
    exact Nat.mod_add_div t j

private theorem oct_plus (k : ℕ) : oct k+2*k=3*k^2 := by
  by_cases zero : k=0
  · simp [zero,oct]
  have eq : 3*k-2+2=3*k := by omega
  calc
    oct k+2*k = k*(3*k-2+2) := by rw [Nat.mul_add, Nat.mul_comm k 2]
    _ = 3*k^2 := by rw [eq]; ring

private abbrev modulus (a b : ℕ) : ℕ := 2*3^a*5^b

private theorem ternary_cover (a : ℕ) : DoubleCover (2*3^a) := by
  induction a with
  | zero => simpa using power_cover 1
  | succ a ih =>
    rw [pow_succ,←mul_assoc]
    apply multiply_cover (by positivity) (by decide) _ ih
    have low : 0 < (3 : ℕ)^a := by positivity
    omega

private theorem modulus_cover (a b : ℕ) (large : 0 < a ∨ b=0) :
    DoubleCover (modulus a b) := by
  by_cases ha : 0 < a
  · clear large
    induction b with
    | zero => simpa [modulus] using ternary_cover a
    | succ b ih =>
      have small : 5 ≤ 2*modulus a b := by
        have a3 : 3 ≤ (3 : ℕ)^a := by
          simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) ha)
        have b5 : 0 < (5 : ℕ)^b := by positivity
        dsimp [modulus]
        calc
          5 ≤ 2*(2*3*1) := by decide
          _ ≤ _ := by
            gcongr
            omega
      have eval : modulus a (b+1)=modulus a b*5 := by simp [modulus,pow_succ,mul_assoc]
      rw [eval]
      exact multiply_cover (by dsimp [modulus]; positivity) (by decide) small ih
  · simpa [modulus,large.resolve_left ha] using ternary_cover a

/-- A square-difference certificate using a practical modulus supported on
    2, 3 and 5. The quotient is allowed to be composite. -/
theorem represented_from_odd_prime_powers (n k a b : ℕ) (h : 0 < a ∨ b=0)
    (congruence : oct k ≡ n [MOD modulus a b])
    (below : oct k < n) (bound : n ≤ oct k+2*(modulus a b)^2) :
    ∃ p k : ℕ, IsPractical p ∧ n=p+oct k := by
  let m := modulus a b
  have mpos : 0 < m := by dsimp [m,modulus]; positivity
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' below.le).mp congruence
  change n-oct k=m*q at hq
  have qpos : 0 < q := by
    by_contra! hn
    have zero : q=0 := by omega
    simp [zero] at hq
    omega
  have multBound : m*q ≤ m*(2*m) := by
    have arithmetic : 2*m^2=m*(2*m) := by ring
    change n ≤ oct k+2*m^2 at bound
    omega
  have qBound := Nat.le_of_mul_le_mul_left multBound mpos
  have allSums := multiply_cover mpos qpos qBound (modulus_cover a b h)
  exact ⟨m*q,k,⟨by positivity,fun x hx => allSums x (by omega)⟩,by omega⟩

private theorem oct_mod_two (k : ℕ) : oct k ≡ k [MOD 2] := by
  have e := congrArg (fun x : ℕ => x%2) (oct_plus k)
  have binary : k%2=0 ∨ k%2=1 := by have := Nat.mod_lt k (by decide : 0 < 2); omega
  change oct k%2=k%2
  rcases binary with h | h
  · simp [oct,Nat.mul_mod,h]
  · simpa [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,h] using e

private theorem oct_int (k : ℕ) : (oct k : ℤ)=3*(k : ℤ)^2-2*k := by
  have h : (oct k : ℤ)+2*k=3*(k : ℤ)^2 := by exact_mod_cast oct_plus k
  omega

private theorem oct_difference {k l : ℕ} (less : k < l) :
    oct l=oct k+(l-k)*(3*(l+k)-2) := by
  have positive : 2 ≤ 3*(l+k) := by omega
  have hl := oct_int l
  have hk := oct_int k
  generalize oct l = ol at hl ⊢
  generalize oct k = ok at hk ⊢
  have cast : (ol : ℤ) = ((ok+(l-k)*(3*(l+k)-2) : ℕ) : ℤ) := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub less.le,Nat.cast_sub positive,
      Nat.cast_ofNat,hl,hk]
    ring
  exact Int.ofNat_injective cast

private theorem modulus_injective_ordered (a : ℕ) {k l : ℕ}
    (less : k < l) (range : l < modulus a 0)
    (congruent : oct k ≡ oct l [MOD modulus a 0]) : False := by
  let c := 3*(l+k)-2
  have diff := oct_difference less
  change oct l=oct k+(l-k)*c at diff
  have orig := (Nat.modEq_iff_dvd' (show oct k ≤ oct l by omega)).mp congruent
  have eval : oct l-oct k=(l-k)*c := by omega
  rw [eval] at orig
  have threeDiv : (3:ℕ)^a ∣ modulus a 0 := by
    exact ⟨2,by simp [modulus,mul_comm]⟩
  have dv3 : (3:ℕ)^a ∣ (l-k)*c := threeDiv.trans orig
  have cShape : c=3*(l+k-1)+1 := by dsimp [c]; omega
  have c3 : ¬ 3∣c := by
    rintro ⟨u,hu⟩
    omega
  have cop : ((3:ℕ)^a).Coprime c :=
    (((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr c3).pow_left _
  have leftThree := cop.dvd_of_dvd_mul_right dv3
  have modTwo := congruent.of_dvd (show 2∣modulus a 0 by simp [modulus])
  have parity : k ≡ l [MOD 2] := ((oct_mod_two k).symm.trans modTwo).trans (oct_mod_two l)
  have leftTwo := (Nat.modEq_iff_dvd' less.le).mp parity
  have split := ((by decide : Nat.Coprime 2 3).pow_right a).mul_dvd_of_dvd_of_dvd leftTwo leftThree
  have div : modulus a 0 ∣ l-k := by simpa [modulus] using split
  have min := Nat.le_of_dvd (show 0 < l-k by omega) div
  omega

private theorem modulus_injective (a : ℕ) {k l : ℕ}
    (hk : k < modulus a 0) (hl : l < modulus a 0)
    (eq : oct k ≡ oct l [MOD modulus a 0]) : k=l := by
  rcases lt_trichotomy k l with less | same | greater
  · exact (modulus_injective_ordered a less hl eq).elim
  · exact same
  · exact (modulus_injective_ordered a greater hk eq.symm).elim

/-- The octagonal polynomial permutes residues modulo twice every power of
    three, so the representative tested by the certificate is unique. -/
theorem unique_ternary_root (n a : ℕ) :
    ∃! k : ℕ, k < modulus a 0 ∧ oct k ≡ n [MOD modulus a 0] := by
  let m := modulus a 0
  have mpos : 0 < m := by dsimp [m,modulus]; positivity
  let f : Fin m → Fin m := fun k => ⟨oct k%m,Nat.mod_lt _ mpos⟩
  have inj : Function.Injective f := by
    intro k l h
    apply Fin.ext
    exact modulus_injective a k.isLt l.isLt (congrArg Fin.val h)
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj ⟨n%m,Nat.mod_lt _ mpos⟩
  refine ⟨k,⟨k.isLt,congrArg Fin.val hk⟩,?_⟩
  exact fun l data => modulus_injective a data.1 k.isLt (data.2.trans (congrArg Fin.val hk).symm)

/-- Half of the residues in each complete block between m squared and twice
    m squared have this certificate, for each m equal to twice a power of three. -/
theorem many_represented_in_ternary_window (a : ℕ) :
    ∃ s : Finset ℕ, s.card=modulus a 0*(modulus a 0/2) ∧
      ∀ n ∈ s, (modulus a 0)^2 ≤ n ∧ n < 2*(modulus a 0)^2 ∧
        ∃ p k : ℕ, IsPractical p ∧ n=p+oct k := by
  let m := modulus a 0
  have mpos : 0 < m := by dsimp [m,modulus]; positivity
  let f (x : ℕ × ℕ) := m^2+x.1*m+oct x.2%m
  let pairs := range m ×ˢ range (m/2)
  have moved (x : ℕ × ℕ) : f x%m=oct x.2%m := by
    dsimp [f]
    simp [Nat.add_mod,pow_two]
  let s := pairs.image f
  refine ⟨s,?_,?_⟩
  · have inj : Set.InjOn f ↑pairs := by
      intro x hx y hy same
      have xr := mem_product.mp (show x∈pairs from hx)
      have yr := mem_product.mp (show y∈pairs from hy)
      have xSmall := (mem_range.mp xr.2).trans_le (Nat.div_le_self m 2)
      have ySmall := (mem_range.mp yr.2).trans_le (Nat.div_le_self m 2)
      have mods : oct x.2%m=oct y.2%m := by rw [←moved,←moved,same]
      have kSame : x.2=y.2 := modulus_injective a xSmall ySmall mods
      dsimp [f] at same
      rw [kSame] at same
      have ms : x.1*m=y.1*m := by omega
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right mpos ms) kSame
    calc
      s.card = pairs.card := card_image_of_injOn inj
      _ = _ := by simp [pairs,m]
  · intro n hn
    obtain ⟨⟨j,k⟩,hjk,rfl⟩ := mem_image.mp hn
    obtain ⟨hj,hk⟩ := mem_product.mp hjk
    have jSmall : j < m := mem_range.mp hj
    have kSmall : k < m/2 := mem_range.mp hk
    have twiceSmall : 2*k < m := by omega
    have low : m^2 ≤ f (j,k) := by dsimp [f]; omega
    have hi : f (j,k) < 2*m^2 := by
      have md := Nat.mod_lt (oct k) mpos
      have t1 : j*m+oct k%m < (j+1)*m := by rw [Nat.add_mul]; omega
      have t2 := Nat.mul_le_mul_right m (show j+1 ≤ m by omega)
      have mSquared : m*m=m^2 := by ring
      change m^2+j*m+oct k%m < 2*m^2
      omega
    have rSmall : oct k < m^2 := by
      have sq := (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mpr twiceSmall
      have h := oct_plus k
      have bound : 3*k^2 ≤ (2*k)^2 := by nlinarith only
      omega
    have congruence : oct k ≡ f (j,k) [MOD m] := (moved (j,k)).symm
    refine ⟨low,hi, represented_from_odd_prime_powers _ k a 0 (Or.inr rfl) congruence ?_ ?_⟩
    · omega
    · change _ ≤ oct k+2*m^2
      omega

private abbrev HasSmoothWitness (n : ℕ) : Prop :=
  ∃ k a b : ℕ, (0 < a ∨ b=0) ∧ oct k ≡ n [MOD modulus a b] ∧
    oct k < n ∧ n ≤ oct k+2*(modulus a b)^2

/-- The residue construction for moduli supported on 2, 3 and 5. -/
def H1 : Prop :=
  ∀ n : ℕ, HasSmoothWitness n → ∃ p k : ℕ, IsPractical p ∧ n=p+oct k

/-- The upper bound away from the residue construction. -/
def H2 : Prop :=
  ∀ n ∈ S, ¬ HasSmoothWitness n → n ≤ 4005819

theorem smooth_modulus_case : H1 := by
  rintro n ⟨k,a,b,valid,residue,below,bound⟩
  exact represented_from_odd_prime_powers n k a b valid residue below bound

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1.H2 := by
  intro dealt pending n hn
  apply pending n hn
  intro witness
  exact hn.2 (dealt n witness)

end OMA.R_oeis_a373610_R1_H2_R2
