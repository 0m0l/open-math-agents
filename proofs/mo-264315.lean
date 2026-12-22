import OMAStatements.S_mo_264315
import Mathlib

/-!
Compare b with a chosen root y modulo A = |a|. Split A = uv by
taking u to be the gcd with b-y. Then gcd(u,v) is the largest t
dividing v with t² dividing 4d. For fixed v this gives disjoint
blocks of codes, with the position given by the distance from √d
in units of lcm(u,v). Summing the block bounds costs a harmonic sum.
-/

open OMA.S_mo_264315 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_264315.main := by
  classical
  refine ⟨4 * (1 / Real.log 2 + 1), ?_⟩
  intro d hd _ S hS
  have key (u v t : ℤ) (ht : 0 < t) (htv : t ∣ v) (htd : t^2 ∣ 4 * (d : ℤ))
      (z w q : ℤ) (hz : IsCoprime v z)
      (he : 4 * (d : ℤ) = (u*z + v*w)^2 - 4*u*v*q) : t ∣ u := by
    obtain ⟨g,T,U,hg,hc,et,eu⟩ := Int.exists_gcd_one'
      (show 0 < Int.gcd t u from Int.gcd_pos_of_ne_zero_left u ht.ne')
    have hT : T ∣ v := dvd_trans ⟨_, et⟩ htv
    have cp := Int.isCoprime_iff_gcd_eq_one.mpr hc
    have cz := hz.of_isCoprime_of_dvd_left hT
    obtain ⟨r,hr⟩ := htv
    obtain ⟨s,hs⟩ := htd
    rw [hr,et,eu] at he
    rw [et] at hs
    have eq : (U*z + T*r*w)^2 - 4*U*T*r*q = T^2*s := by
      apply mul_left_cancel₀ (show (g : ℤ)^2 ≠ 0 by positivity)
      linear_combination hs - he
    have dv : T ∣ (U*z)*(U*z) := by
      refine ⟨T*s + 4*U*r*q - 2*U*z*r*w - T*r^2*w^2, ?_⟩
      linear_combination eq
    have h1 := (cp.mul_right cz).dvd_of_dvd_mul_left dv
    have h2 := cz.dvd_of_dvd_mul_right h1
    rw [et, eu]
    exact mul_dvd_mul h2 (dvd_refl _)
  let N := Nat.sqrt d
  let Y (a : ℕ) : ℤ := if h : ∃ y : ℤ, (a : ℤ) ∣ y^2 - d then h.choose else 0
  let P (f : ℤ × ℤ × ℤ) (u v k : ℕ) : Prop :=
    0 < u ∧ 0 < v ∧ f.1.natAbs = u*v ∧ u*v ≤ N ∧
    (u : ℤ) ∣ f.2.1 - Y f.1.natAbs ∧ (v : ℤ) ∣ f.2.1 + Y f.1.natAbs ∧
    (∀ t : ℕ, 0 < t → t ∣ v → (t : ℤ)^2 ∣ 4 * (d : ℤ) → t ∣ u) ∧
    (↑(u.gcd v) : ℤ)^2 ∣ 4 * (d : ℤ) ∧
    k < 2 * u.gcd v ∧
    (k : ℤ) * ↑(u.lcm v) ≤ (N : ℤ) - f.2.1 ∧
    (N : ℤ) - f.2.1 < (k+1 : ℤ) * ↑(u.lcm v)
  have build (f : ℤ × ℤ × ℤ) (hf : f ∈ S) : ∃ u v k, P f u v k := by
    obtain ⟨a,b,c⟩ := f
    obtain ⟨he,hn,hr,_⟩ := hS _ hf
    change b^2 - 4*a*c = (d : ℤ) at he
    change a*c < 0 at hn
    change |a+c| < b at hr
    have hb := lt_of_le_of_lt (abs_nonneg _) hr
    obtain ⟨hl,hu⟩ := abs_lt.mp hr
    have hA : 0 < a.natAbs := Int.natAbs_pos.mpr (left_ne_zero_of_mul (ne_of_lt hn))
    have hN : (N : ℤ)^2 ≤ d := by rw [sq]; exact_mod_cast Nat.sqrt_le d
    have bn : b ≤ N := by
      have : b.toNat ^ 2 ≤ d := by
        zify
        rw [Int.toNat_of_nonneg hb.le]
        nlinarith
      have h := Nat.le_sqrt.mpr (by rw [sq] at this; exact this : b.toNat*b.toNat ≤ d)
      unfold N
      omega
    have an : a.natAbs ≤ N := by
      apply Nat.le_sqrt.mpr
      zify
      rw [← sq, sq_abs]
      nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < b+(a+c) by omega), sq_nonneg (a-c), sq_nonneg c]
    have gap : (N : ℤ) - b < 2 * (a.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      by_contra! h
      have hs := (sq_le_sq₀ (show 0 ≤ b + 2*|a| by positivity) (show 0 ≤ (N : ℤ) by positivity)).mpr (by omega)
      rcases le_total 0 a with ha | ha
      · rw [abs_of_nonneg ha] at hs
        nlinarith [mul_nonneg ha (show 0 ≤ b+a+c by omega)]
      · rw [abs_of_nonpos ha] at hs
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (show 0 ≤ b-a-c by omega)]
    have dx : (a.natAbs : ℤ) ∣ b^2 - d := by
      rw [Int.natCast_natAbs, abs_dvd]
      exact ⟨4*c, by linarith⟩
    let y := Y a.natAbs
    have dy : (a.natAbs : ℤ) ∣ y^2 - d := by
      unfold y Y
      rw [dif_pos (show ∃ x : ℤ, (a.natAbs : ℤ) ∣ x^2-d from ⟨b,dx⟩)]
      exact (show ∃ x : ℤ, (a.natAbs : ℤ) ∣ x^2-d from ⟨b,dx⟩).choose_spec
    obtain ⟨u,V,z,hp,hz,ea,ez⟩ := Int.exists_gcd_one'
      (show 0 < Int.gcd (a.natAbs : ℤ) (b-y) from
        Int.gcd_pos_of_ne_zero_left _ (by positivity))
    have hv : 0 < V := pos_of_mul_pos_left (by rw [← ea]; positivity) (by positivity)
    let v := V.toNat
    have ev : (v : ℤ) = V := Int.toNat_of_nonneg hv.le
    have av : a.natAbs = u*v := by exact_mod_cast (show (a.natAbs : ℤ) = ↑u * ↑v by rw [ev, mul_comm, ← ea])
    have vp : 0 < v := by omega
    have dv : V ∣ b+y := by
      have hh : (a.natAbs : ℤ) ∣ (b-y)*(b+y) := by
        rw [show (b-y)*(b+y) = (b^2-d)-(y^2-d) by ring]
        exact dvd_sub dx dy
      rw [ea, ez, mul_comm V, mul_comm z, mul_assoc] at hh
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hz).dvd_of_dvd_mul_left
        ((mul_dvd_mul_iff_left (by positivity : (u : ℤ) ≠ 0)).mp hh)
    obtain ⟨w,hw⟩ := dv
    obtain ⟨q,hq⟩ := dx
    rw [ea] at hq
    have eq : 4 * (d : ℤ) = ((u : ℤ)*z + V*w)^2 - 4*u*V*q := by
      rw [← hw, mul_comm (u : ℤ), ← ez]
      linear_combination -4*hq
    let g := u.gcd v
    let L := u.lcm v
    have gl : g*L = a.natAbs := (Nat.gcd_mul_lcm u v).trans av.symm
    have lp : 0 < (L : ℤ) := by have : 0 < L := Nat.pos_of_mul_pos_left (gl.symm ▸ hA : 0 < g*L); omega
    let k := ((N : ℤ)-b) / L
    have kp : 0 ≤ k := Int.ediv_nonneg (by omega) lp.le
    have lo : k * L ≤ (N : ℤ)-b := Int.ediv_mul_le _ lp.ne'
    have hi : (N : ℤ)-b < (k+1)*L := (Int.ediv_lt_iff_lt_mul lp).mp (by unfold k; omega)
    have kl : k < 2 * (g : ℤ) := by
      apply lt_of_mul_lt_mul_right _ lp.le
      rw [mul_assoc, ← Nat.cast_mul, gl]
      exact lo.trans_lt gap
    refine ⟨u,v,k.toNat,hp,vp,av,av ▸ an,⟨z, by change b-y = _; rw [ez,mul_comm]⟩,
      ⟨w, by change b+y = _; rw [ev,hw]⟩,?_,?_,by change k.toNat < 2*g; omega,?_,?_⟩
    · intro t ht tv td
      have tv' : (t : ℤ) ∣ V := ev ▸ (Int.natCast_dvd_natCast.mpr tv)
      exact Int.natCast_dvd_natCast.mp (key u V t (by positivity) tv' td z w q
        (Int.isCoprime_iff_gcd_eq_one.mpr hz) eq)
    · have gu : (g : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)
      have gv : (g : ℤ) ∣ V := ev ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u v)
      rw [eq]
      apply dvd_sub
      · exact pow_dvd_pow_of_dvd (dvd_add (dvd_mul_of_dvd_left gu _) (dvd_mul_of_dvd_left gv _)) _
      · rw [sq, show 4*(u : ℤ)*V*q = (u*V)*(4*q) by ring]
        exact dvd_mul_of_dvd_left (mul_dvd_mul gu gv) _
    · rw [Int.toNat_of_nonneg kp]
      exact lo
    · rw [Int.toNat_of_nonneg kp]
      exact hi
  choose! U V K H using build
  let J (f : ℤ × ℤ × ℤ) := 2 * (U f - (U f).gcd (V f)) + K f
  let F (f : ℤ × ℤ × ℤ) : Σ _ : ℕ, ℕ × Bool := ⟨V f, J f, decide (0 < f.1)⟩
  let B := (Icc 1 N).sigma fun v => range (2*N/v) ×ˢ (univ : Finset Bool)
  have bd (f) (hf : f ∈ S) : J f < 2 * U f := by
    obtain ⟨hu,_,_,_,_,_,_,_,hk,_⟩ := H f hf
    have := Nat.le_of_dvd hu (Nat.gcd_dvd_left (U f) (V f))
    unfold J
    omega
  have inj : Set.InjOn F S := by
    intro f hf e he h
    change f ∈ S at hf
    change e ∈ S at he
    have hv : V f = V e := congrArg Sigma.fst h
    have hj : J f = J e := congrArg (fun x : Σ _ : ℕ, ℕ × Bool => x.2.1) h
    have hs : (0 < f.1) ↔ (0 < e.1) := by
      simpa [F] using congrArg (fun x : Σ _ : ℕ, ℕ × Bool => x.2.2) h
    have step (x y) (hx : x ∈ S) (hy : y ∈ S) (v : V x = V y) (j : J x = J y) :
        U x ≤ U y := by
      obtain ⟨hu,_,_,_,_,_,_,hdv,_⟩ := H x hx
      obtain ⟨_,_,_,_,_,_,hy',_⟩ := H y hy
      let g := (U x).gcd (V x)
      have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hu
      have gx : g ∣ U x := Nat.gcd_dvd_left .. 
      have gy : g ∣ U y := hy' g gp (v ▸ Nat.gcd_dvd_right (U x) (V x)) hdv
      by_contra! hlt
      have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub gx gy)
      have l := bd y hy
      rw [← j] at l
      unfold J at l
      unfold g at le
      omega
    have hu := le_antisymm (step f e hf he hv hj) (step e f he hf hv.symm hj.symm)
    unfold J at hj
    rw [hu,hv] at hj
    have hk := Nat.add_left_cancel hj
    obtain ⟨_,_,ha,_,hm,hp,_,_,_,hl,hr⟩ := H f hf
    obtain ⟨_,_,ha',_,hm',hp',_,_,_,hl',hr'⟩ := H e he
    rw [hu,hv] at ha
    have aa := ha.trans ha'.symm
    have ae : f.1 = e.1 := by omega
    rw [hu,aa] at hm
    rw [hv,aa] at hp
    rw [hu,hv,hk] at hl hr
    have du : (U e : ℤ) ∣ f.2.1 - e.2.1 := by
      rw [show f.2.1 - e.2.1 = (f.2.1 - Y e.1.natAbs) - (e.2.1 - Y e.1.natAbs) by ring]
      exact dvd_sub hm hm'
    have dv : (V e : ℤ) ∣ f.2.1 - e.2.1 := by
      rw [show f.2.1 - e.2.1 = (f.2.1 + Y e.1.natAbs) - (e.2.1 + Y e.1.natAbs) by ring]
      exact dvd_sub hp hp'
    have dl := Nat.lcm_dvd (Int.natCast_dvd.mp du) (Int.natCast_dvd.mp dv)
    have be : f.2.1 = e.2.1 := by
      by_contra ne
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) dl
      simp only [add_mul, one_mul] at hr hr'
      omega
    have ef := (hS f hf).1
    rw [ae,be] at ef
    have ce : f.2.2 = e.2.2 := by
      apply mul_left_cancel₀ (show 4*e.1 ≠ 0 from mul_ne_zero (by norm_num)
        (left_ne_zero_of_mul (ne_of_lt (hS e he).2.1)))
      linarith [(hS e he).1]
    exact Prod.ext ae (Prod.ext be ce)
  have card : S.card ≤ B.card := by
    apply card_le_card_of_injOn F _ inj
    intro f hf
    obtain ⟨hu,hv,_,hm,_⟩ := H f hf
    have vl := (Nat.le_mul_of_pos_left (V f) hu).trans hm
    have jl : J f < 2*N/V f := by
      apply lt_of_lt_of_le (bd f hf)
      apply Nat.le_div_iff_mul_le hv |>.mpr
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hm
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hv,vl⟩, mem_product.mpr ⟨mem_range.mpr jl,mem_univ _⟩⟩
  have np : 0 < N := by unfold N; have := Nat.le_sqrt.mpr (show 1*1 ≤ d by omega); omega
  have ns : (N : ℝ) ≤ Real.sqrt d := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [sq]; exact_mod_cast Nat.sqrt_le d
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ld : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have lh : (harmonic N : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log d := by
    refine (harmonic_le_one_add_log N).trans ?_
    have l := Real.log_le_log (show (0 : ℝ) < N by positivity)
      (show (N : ℝ) ≤ d by exact_mod_cast Nat.sqrt_le_self d)
    have r := (le_div_iff₀ log2).mpr (show 1 * Real.log 2 ≤ Real.log d by simpa using ld)
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith
  calc
    (S.card : ℝ) ≤ B.card := by exact_mod_cast card
    _ = ∑ v ∈ Icc 1 N, ((↑(2*N/v) : ℝ) * 2) := by
      simp [B,card_sigma]
    _ ≤ ∑ v ∈ Icc 1 N, 4 * (N : ℝ) * (v : ℝ)⁻¹ := by
      apply sum_le_sum
      intro v hv
      have vp : 0 < v := (mem_Icc.mp hv).1
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (v : ℝ))]
      have h : (↑(2*N/v) : ℝ) * v ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*N) v
      linarith
    _ = 4 * (N : ℝ) * harmonic N := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, ← mul_sum]
      simp
    _ ≤ 4 * Real.sqrt d * ((1 / Real.log 2 + 1) * Real.log d) := by
      have hh : 0 ≤ (harmonic N : ℝ) := by rw [harmonic_eq_sum_Icc]; positivity
      exact mul_le_mul (by gcongr) lh hh (by positivity)
    _ = _ := by ring
