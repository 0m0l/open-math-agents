import OMAStatements.S_mo_468881
import Mathlib

open OMA.S_mo_468881

namespace OMA.P_mo_468881

lemma absR (z : ℤ) (n : ℕ) : Int.natAbs z ≤ n ↔ |(z : ℝ)| ≤ (n : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast Iff.rfl

lemma defectR (f : Slope) (p q : ℤ) :
    |(f.val (p+q) : ℝ) - f.val p - f.val q| ≤ (f.bound : ℝ) := by
  exact_mod_cast (absR _ _).mp (f.defect p q)

lemma multiple (f : Slope) (p : ℤ) (k : ℕ) (hk : 0 < k) :
    |(f.val ((k : ℤ)*p) : ℝ) - (k : ℝ)*f.val p| ≤ (k : ℝ)*f.bound := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; simp
    have h1 := abs_le.mp (ih (by omega))
    have h2 := abs_le.mp (defectR f ((k : ℤ)*p) p)
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul]
    apply abs_le.mpr
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma ratioR (f : Slope) (m n : ℕ) :
    |(n : ℝ)*f.val m - (m : ℝ)*f.val n| ≤ ((m : ℝ)+n)*f.bound := by
  have hz := abs_le.mp (defectR f 0 0)
  simp only [zero_add, sub_self, zero_sub] at hz
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero, Int.cast_zero, zero_mul, sub_zero, zero_add, abs_mul, Nat.abs_cast]
    gcongr
    exact abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, Int.cast_zero, zero_mul, zero_sub, add_zero, abs_neg, abs_mul, Nat.abs_cast]
    gcongr
    exact abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have h1 := abs_le.mp (multiple f m n (by omega))
  have h2 := abs_le.mp (multiple f n m (by omega))
  rw [mul_comm (n : ℤ) (m : ℤ)] at h1
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2], by linarith [h1.2,h2.1]⟩

lemma intervals (v w : ℕ → ℝ) (C : ℝ) (hw : ∀ n, 0 < w n)
    (h : ∀ i j, |w j * v i - w i * v j| ≤ (w i + w j)*C) :
    ∃ r : ℝ, ∀ i, |v i - w i*r| ≤ C := by
  let L := Set.range (fun i => (v i-C)/w i)
  have hl (i j : ℕ) : (v i-C)/w i ≤ (v j+C)/w j := by
    apply (div_le_div_iff₀ (hw i) (hw j)).2
    nlinarith [(abs_le.mp (h i j)).2]
  have hb : BddAbove L := ⟨(v 0+C)/w 0, by rintro _ ⟨i,rfl⟩; exact hl i 0⟩
  refine ⟨sSup L, fun i => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hu := csSup_le (show L.Nonempty from ⟨_, ⟨0,rfl⟩⟩) (by rintro _ ⟨j,rfl⟩; exact hl j i)
    have := (le_div_iff₀ (hw i)).mp hu
    linarith
  · have hd := le_csSup hb (show (v i-C)/w i ∈ L from ⟨i,rfl⟩)
    have := (div_le_iff₀ (hw i)).mp hd
    linarith

lemma slopeExists (f : Slope) : ∃ r : ℝ, ∃ C : ℝ, ∀ p : ℤ,
    |(f.val p : ℝ) - (p : ℝ)*r| ≤ C := by
  obtain ⟨r, hr⟩ := intervals (fun n => f.val (Int.ofNat (n+1))) (fun n => (n:ℝ)+1) f.bound
    (by intro n; positivity) (by intro i j; simpa using ratioR f (i+1) (j+1))
  have hp (n : ℕ) (hn : 0 < n) : |(f.val n : ℝ) - (n : ℝ)*r| ≤ f.bound := by
    cases n with
    | zero => omega
    | succ n => simpa using hr n
  have hz := abs_le.mp (defectR f 0 0)
  simp only [zero_add, sub_self, zero_sub] at hz
  refine ⟨r, 3*(f.bound : ℝ), fun p => ?_⟩
  cases p with
  | ofNat n =>
    cases n with
    | zero =>
      simp
      have hn : 0 ≤ (f.bound : ℝ) := by positivity
      exact abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    | succ n => exact (hp (n+1) (by omega)).trans (by linarith [show 0 ≤ (f.bound : ℝ) by positivity])
  | negSucc n =>
    have h1 := abs_le.mp (hp (n+1) (by omega))
    have h2 := abs_le.mp (defectR f (Int.negSucc n) (n+1 : ℕ))
    simp only [Int.negSucc_eq, neg_add_cancel, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at h2 ⊢
    push_cast at h1 ⊢
    exact abs_le.mpr ⟨by linarith [h1.1,h1.2,h2.1,h2.2,hz.1,hz.2], by linarith [h1.1,h1.2,h2.1,h2.2,hz.1,hz.2]⟩

lemma powSplit (k l : ℕ) (h : k ≤ l) : (2:ℝ)^l = 2^k*2^(l-k) := by
  rw [← pow_add, Nat.add_sub_of_le h]

lemma dyadExists (a : DyadicCauchy) : ∃ r : ℝ, ∃ C : ℝ, ∀ k : ℕ,
    |(a.seq k : ℝ) - (2:ℝ)^k*r| ≤ C := by
  have hp (i j : ℕ) (hij : i ≤ j) :
      |(2:ℝ)^j*a.seq i - (2:ℝ)^i*a.seq j| ≤ ((2:ℝ)^i+2^j)*a.modulus := by
    have h : |(2:ℝ)^(j-i)*a.seq i - a.seq j| ≤ (a.modulus : ℝ)*2^(j-i) := by
      exact_mod_cast (absR _ _).mp (a.cauchy i j hij)
    rw [powSplit i j hij, show (2:ℝ)^i * 2^(j-i) * a.seq i - 2^i * a.seq j =
      2^i * (2^(j-i)*a.seq i - a.seq j) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^i)]
    calc
      _ ≤ (2:ℝ)^i * ((a.modulus : ℝ)*2^(j-i)) := by gcongr
      _ = (2:ℝ)^j * a.modulus := by rw [powSplit i j hij]; ring
      _ ≤ _ := by
        rw [← powSplit i j hij]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [show 0 ≤ (2:ℝ)^i by positivity]
  obtain ⟨r,hr⟩ := intervals (fun n => a.seq n) (fun n => (2:ℝ)^n) a.modulus
    (by intro n; positivity) (by
      intro i j
      rcases le_total i j with h|h
      · exact hp i j h
      · rw [abs_sub_comm, add_comm]; exact hp j i h)
  exact ⟨r, _, hr⟩

lemma boundedUnique (w : ℕ → ℝ) (hw : ∀ B : ℝ, ∃ n, B < w n)
    (v z : ℕ → ℝ) (r s A B D : ℝ)
    (hv : ∀ n, |v n-w n*r| ≤ A) (hz : ∀ n, |z n-w n*s| ≤ B)
    (hd : ∀ n, |v n-z n| ≤ D) : r = s := by
  by_contra h
  have hp : 0 < |r-s| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := hw ((A+B+D)/|r-s|)
  have hh := (div_lt_iff₀ hp).mp hn
  have he : |w n*(r-s)| ≤ A+B+D := calc
    _ = |(z n-w n*s)-(v n-w n*r)+(v n-z n)| := by ring_nf
    _ ≤ |z n-w n*s| + |v n-w n*r| + |v n-z n| := by
      exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ _ := by linarith [hz n,hv n,hd n]
  rw [abs_mul] at he
  have := mul_le_mul_of_nonneg_right (le_abs_self (w n)) hp.le
  linarith

lemma difference {v z t r : ℝ} {A B : ℝ} (h : |v-t*r| ≤ A) (h' : |z-t*r| ≤ B) :
    |v-z| ≤ A+B := by
  rw [show v-z = (v-t*r)-(z-t*r) by ring]
  exact (abs_sub _ _).trans (add_le_add h h')

lemma unboundedNat (B : ℝ) : ∃ n : ℕ, B < (n : ℝ) := exists_nat_gt B

lemma unboundedPow (B : ℝ) : ∃ n : ℕ, B < (2:ℝ)^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  exact ⟨n, hn.trans (by exact_mod_cast n.lt_two_pow_self)⟩

noncomputable def slopeR (f : Slope) : ℝ := Classical.choose (slopeExists f)
lemma slopeNear (f : Slope) : ∃ C : ℝ, ∀ p : ℤ, |(f.val p : ℝ)-(p : ℝ)*slopeR f| ≤ C :=
  Classical.choose_spec (slopeExists f)

noncomputable def dyadR (a : DyadicCauchy) : ℝ := Classical.choose (dyadExists a)
lemma dyadNear (a : DyadicCauchy) : ∃ C : ℝ, ∀ k : ℕ, |(a.seq k : ℝ)-(2:ℝ)^k*dyadR a| ≤ C :=
  Classical.choose_spec (dyadExists a)

lemma slopeSame (f g : Slope) : SlopeEquiv f g ↔ slopeR f = slopeR g := by
  obtain ⟨A,hA⟩ := slopeNear f
  obtain ⟨B,hB⟩ := slopeNear g
  constructor
  · rintro ⟨D,hD⟩
    exact boundedUnique (fun n => n) unboundedNat (fun n => f.val n) (fun n => g.val n)
      _ _ A B D (by intro n; exact_mod_cast hA n) (by intro n; exact_mod_cast hB n)
      (by intro n; exact_mod_cast (absR _ _).mp (hD n))
  · intro h
    obtain ⟨D,hD⟩ := exists_nat_gt (A+B)
    exact ⟨D, fun p => (absR _ _).mpr (by push_cast; exact (difference (hA p) (h ▸ hB p)).trans hD.le)⟩

lemma dyadSame (a b : DyadicCauchy) : DyadicEquiv a b ↔ dyadR a = dyadR b := by
  obtain ⟨A,hA⟩ := dyadNear a
  obtain ⟨B,hB⟩ := dyadNear b
  constructor
  · rintro ⟨D,hD⟩
    exact boundedUnique (fun n => 2^n) unboundedPow (fun n => a.seq n) (fun n => b.seq n)
      _ _ A B D hA hB (by intro n; exact_mod_cast (absR _ _).mp (hD n))
  · intro h
    obtain ⟨D,hD⟩ := exists_nat_gt (A+B)
    exact ⟨D, fun n => (absR _ _).mpr (by push_cast; exact (difference (hA n) (h ▸ hB n)).trans hD.le)⟩

noncomputable def floorSlope (r : ℝ) : Slope where
  val := fun p => ⌊(p : ℝ)*r⌋
  bound := 3
  defect := fun p q => (absR _ _).mpr (by
    push_cast
    apply abs_le.mpr
    have h1 := Int.floor_le ((p:ℝ)*r)
    have h2 := Int.lt_floor_add_one ((p:ℝ)*r)
    have h3 := Int.floor_le ((q:ℝ)*r)
    have h4 := Int.lt_floor_add_one ((q:ℝ)*r)
    have h5 := Int.floor_le (((p:ℝ)+q)*r)
    have h6 := Int.lt_floor_add_one (((p:ℝ)+q)*r)
    constructor <;> linarith)

noncomputable def floorDyad (r : ℝ) : DyadicCauchy where
  seq := fun k => ⌊(2:ℝ)^k*r⌋
  modulus := 2
  cauchy := fun k l h => (absR _ _).mpr (by
    push_cast
    have hp : (1:ℝ) ≤ 2^(l-k) := by exact_mod_cast (Nat.one_le_two_pow (n := l-k))
    have hh := powSplit k l h
    have h1 := Int.floor_le ((2:ℝ)^k*r)
    have h2 := Int.lt_floor_add_one ((2:ℝ)^k*r)
    have h3 := Int.floor_le ((2:ℝ)^l*r)
    have h4 := Int.lt_floor_add_one ((2:ℝ)^l*r)
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2:ℝ)^(l-k) by positivity)
    have hm' := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ (2:ℝ)^(l-k) by positivity)
    rw [hh] at h3 h4 ⊢
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)

lemma floorNear (x : ℝ) : |(⌊x⌋ : ℝ)-x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

lemma floorSlopeR (r : ℝ) : slopeR (floorSlope r) = r := by
  obtain ⟨A,hA⟩ := slopeNear (floorSlope r)
  exact boundedUnique (fun n => n) unboundedNat (fun n => (floorSlope r).val n) (fun n => (floorSlope r).val n)
    _ _ A 1 0 (by intro n; exact_mod_cast hA n) (by intro n; exact floorNear _) (by simp)

lemma floorDyadR (r : ℝ) : dyadR (floorDyad r) = r := by
  obtain ⟨A,hA⟩ := dyadNear (floorDyad r)
  exact boundedUnique (fun n => 2^n) unboundedPow (fun n => (floorDyad r).seq n) (fun n => (floorDyad r).seq n)
    _ _ A 1 0 hA (fun n => floorNear _) (by simp)

noncomputable def slopeQuot : EudoxusReal ≃ ℝ :=
  Equiv.ofBijective (Quot.lift slopeR (fun f g h => (slopeSame f g).mp h))
    ⟨by intro a b; induction a using Quot.ind; induction b using Quot.ind
        intro h; exact Quot.sound ((slopeSame _ _).mpr h),
      fun r => ⟨toEudoxus (floorSlope r),floorSlopeR r⟩⟩

noncomputable def dyadQuot : DyadicCauchyReal ≃ ℝ :=
  Equiv.ofBijective (Quot.lift dyadR (fun a b h => (dyadSame a b).mp h))
    ⟨by intro a b; induction a using Quot.ind; induction b using Quot.ind
        intro h; exact Quot.sound ((dyadSame _ _).mpr h),
      fun r => ⟨Quot.mk _ (floorDyad r),floorDyadR r⟩⟩

lemma compositionNear (f g : Slope) : ∃ C : ℝ, ∀ p : ℤ,
    |(f.val (g.val p) : ℝ)-(p : ℝ)*(slopeR f*slopeR g)| ≤ C := by
  obtain ⟨A,hA⟩ := slopeNear f
  obtain ⟨B,hB⟩ := slopeNear g
  refine ⟨A+B*|slopeR f|,fun p => ?_⟩
  rw [show (f.val (g.val p) : ℝ)-(p : ℝ)*(slopeR f*slopeR g) =
    ((f.val (g.val p) : ℝ)-(g.val p : ℝ)*slopeR f)+((g.val p : ℝ)-(p : ℝ)*slopeR g)*slopeR f by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  gcongr
  · exact hA _
  · exact hB _

end OMA.P_mo_468881

open OMA.P_mo_468881

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_468881.main := by
  refine ⟨?_, ?_, ⟨slopeQuot.trans dyadQuot.symm⟩, ?_, ?_, ?_⟩
  · intro s
    have h := not_surjective_countable_uncountable (fun n => slopeR (s n))
    rw [Function.Surjective] at h
    push_neg at h
    obtain ⟨r,hr⟩ := h
    refine ⟨floorSlope r,fun n => ⟨?_,?_⟩⟩
    · intro B
      by_contra hB
      push_neg at hB
      exact hr n ((slopeSame _ _).mp ⟨B,hB⟩ |>.symm.trans (floorSlopeR r))
    · intro he
      exact hr n ((congrArg slopeQuot he).symm.trans (floorSlopeR r))
  · intro f m n
    exact (absR _ _).mpr (by push_cast; exact ratioR f m n)
  · intro f g
    obtain ⟨A,hA⟩ := compositionNear f g
    obtain ⟨B,hB⟩ := compositionNear g f
    refine ⟨?_,?_,?_⟩
    · obtain ⟨C,hC⟩ := exists_nat_gt (3*A)
      refine ⟨C, fun p q => (absR _ _).mpr ?_⟩
      push_cast
      have hp := abs_le.mp (hA p)
      have hq := abs_le.mp (hA q)
      have hpq := abs_le.mp (hA (p+q))
      push_cast at hpq
      exact abs_le.mpr ⟨by linarith [hp.1,hp.2,hq.1,hq.2,hpq.1,hpq.2],by linarith [hp.1,hp.2,hq.1,hq.2,hpq.1,hpq.2]⟩
    · obtain ⟨C,hC⟩ := exists_nat_gt (A+B)
      exact ⟨C, fun p => (absR _ _).mpr (by push_cast; exact (difference (hA p) (by simpa [mul_comm (slopeR g)] using hB p)).trans hC.le)⟩
    · intro f' g' hf hg
      obtain ⟨D,hD⟩ := compositionNear f' g'
      obtain ⟨C,hC⟩ := exists_nat_gt (A+D)
      rw [← (slopeSame _ _).mp hf, ← (slopeSame _ _).mp hg] at hD
      exact ⟨C,fun p => (absR _ _).mpr (by push_cast; exact (difference (hA p) (hD p)).trans hC.le)⟩
  · refine ⟨by decide, ⟨2,fun p => ?_⟩, ?_, ?_⟩
    · change Int.natAbs (p/3+(p/3+p/3)-p) ≤ 2
      omega
    · intro B
      refine ⟨3*(B+1 : ℕ),?_⟩
      change B < Int.natAbs ((3*((B:ℤ)+1))/3-0)
      omega
    · intro B
      refine ⟨3*(B+1 : ℕ),?_⟩
      change B < Int.natAbs ((3*((B:ℤ)+1))/3-3*((B:ℤ)+1))
      omega
  · rintro ⟨C,hC⟩
    have h := (absR _ _).mp (hC (C+1 : ℕ) 1)
    simp only [quadFn, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] at h
    have := le_abs_self (((C:ℝ)+1+1)*((C:ℝ)+1+1)-((C:ℝ)+1)*((C:ℝ)+1)-1*1)
    push_cast at h
    nlinarith [show 0 ≤ (C:ℝ) by positivity]
