import OMAStatements.S_mo_175836
import Mathlib.Tactic

/-! Recover the fractions from their left endpoints using Legendre's criterion.
Two distinct fractions with denominators at most K cannot lie in the same interval.
Credit: @RGerhardt-Pressmind. -/
namespace DenominatorBounds
private theorem separation {K D : ℕ} {a x y : ℚ} (hD : K^2 < D)
    (hx : x.den ≤ K) (hy : y.den ≤ K) (lo : a ≤ x * D) (hi : y * D < a+1) :
    ¬ x < y := by
  intro hlt
  have zpos := sub_pos.mpr hlt
  have npos := Rat.num_pos.mpr zpos
  have sn : (1 : ℚ) ≤ ((y-x).num : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ (y-x).num by omega)
  have dn : (y-x).den < D :=
    calc (y-x).den ≤ y.den * x.den :=
          Nat.le_of_dvd (Nat.mul_pos y.den_pos x.den_pos) (Rat.sub_den_dvd _ _)
         _ ≤ K ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hy hx
         _ < D := hD
  have dq : ((y-x).den : ℚ) < D := by exact_mod_cast dn
  have zm : (y-x) * ((y-x).den : ℚ) = ((y-x).num : ℚ) := by simp
  have hm := mul_lt_mul_of_pos_left dq zpos
  linarith
end DenominatorBounds

theorem OMA.solution : type_of% @OMA.S_mo_175836.main := by
  intro n q K m x hq hprec _ promise a ha
  obtain ⟨M,hpos,hK,hdiv⟩ := promise
  let D := q^m
  have ht : 2*K^2 < D := hprec
  have hD : K^2 < D := by omega
  have hd : (0:ℚ) < D := by exact_mod_cast (show 0<D by omega)
  let b := fun i => (a i : ℚ)/(D:ℚ)
  have casts : ((q:ℚ)^m) = (D:ℚ) := by simp [D]
  simp only [casts]
  constructor
  · intro i
    have xi := (Nat.le_of_dvd hpos (hdiv i)).trans hK
    have lo : (a i : ℚ) ≤ (D:ℚ)*x i := by rw [ha i,←casts]; exact Int.floor_le _
    have hi : (D:ℚ)*x i < (a i : ℚ)+1 := by rw [ha i,←casts]; exact Int.lt_floor_add_one _
    have lb : b i ≤ x i := (div_le_iff₀ hd).mpr (by linarith)
    have ub : x i < b i + 1/(D:ℚ) := by
      dsimp [b]; rw [←add_div]; exact (lt_div_iff₀ hd).mpr (by linarith)
    constructor
    · obtain ⟨j,hj⟩ := Real.exists_rat_eq_convergent (ξ := ((b i : ℚ):ℝ)) (q := x i) (by
        have hdist : |b i-x i| < 1/(D:ℚ) := by rw [abs_of_nonpos (sub_nonpos.mpr lb)]; linarith
        have hr : |((b i:ℚ):ℝ)-(x i:ℝ)| < 1/(D:ℝ) := by
          have hh : ((|b i - x i| : ℚ) : ℝ) < ((1 / (D : ℚ) : ℚ) : ℝ) :=
            Rat.cast_lt.mpr hdist
          simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
            Rat.cast_natCast] using hh
        apply hr.trans
        apply one_div_lt_one_div_of_lt (by positivity)
        exact_mod_cast (show 2*(x i).den^2 < D from (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left xi 2)).trans_lt ht))
      exact ⟨j,hj.symm⟩
    · intro y hy low high
      change b i ≤ y at low
      change y < b i + 1/(D:ℚ) at high
      have l : (a i:ℚ) ≤ y*D := (div_le_iff₀ hd).mp low
      have h : y*D < (a i:ℚ)+1 := by
        dsimp [b] at high; rw [←add_div] at high
        exact (lt_div_iff₀ hd).mp high
      exact le_antisymm (le_of_not_gt (DenominatorBounds.separation hD xi hy (by linarith) h))
        (le_of_not_gt (DenominatorBounds.separation hD hy xi l (by linarith)))
  · let N := Finset.univ.lcm (fun i => (x i).den)
    have divides : N ∣ M := Finset.lcm_dvd fun i _ => hdiv i
    have nz : 0 < N := by
      by_contra! h
      have hz : N=0 := by omega
      exact (Nat.ne_of_gt hpos) ((Nat.zero_dvd.mp (hz ▸ divides)))
    exact ⟨nz,(Nat.le_of_dvd hpos divides).trans hK,fun i => Finset.dvd_lcm (Finset.mem_univ i),
      fun z hz => Finset.lcm_dvd fun i _ => hz i⟩
