import OMAStatements.S_mo_404698

open OMA.S_mo_404698

private theorem cross (a b h : ℕ) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    1 ≤ 2*a*b*h ∧ 2*(a+b-1)*h ≤ 2*a*b*h ∧
      (2*(a+b-1)*h = 2*a*b*h ↔ a = 1 ∨ b = 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x+1 := ⟨a-1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y+1 := ⟨b-1, by omega⟩
  have e : x+1+(y+1)-1 = x+y+1 := by omega
  rw [e]
  have E : 2*(x+1)*(y+1)*h = 2*(x+y+1)*h + 2*x*y*h := by ring
  rw [E]
  have H : 1 ≤ 2*(x+y+1)*h := by
    nlinarith [Nat.mul_pos (show 0 < 2*(x+y+1) by omega) hh]
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro he
    have hz : 2*x*y*h = 0 := by omega
    have hz' : x = 0 ∨ y = 0 := by simpa [mul_eq_zero, hh.ne'] using hz
    omega
  · rintro (hx | hy)
    · have : x = 0 := by omega
      simp [this]
    · have : y = 0 := by omega
      simp [this]

private theorem poly (rs : List ℕ) (h : ℕ) (hh : 0 < h)
    (hp : ∀ a ∈ rs, 1 ≤ a) :
    sumSq rs ≤ rs.sum^2 ∧ rs.length ≤ rs.sum ∧
      rs.length ≤ (rs.sum^2 - sumSq rs)*h + 1 ∧
      polyModuliDim rs (h+1) = sumSq rs*h + rs.length ∧
      (rs.map (fun a => fixedDetDim a (h+1))).sum + rs.length*h = sumSq rs*h := by
  induction rs with
  | nil => simp [sumSq, polyModuliDim]
  | cons a rs ih =>
    have ha := hp a (by simp)
    obtain ⟨hs, hl, hc, hm, hf⟩ := ih (fun b hb => hp b (by simp [hb]))
    simp only [sumSq, polyModuliDim, List.map_cons, List.sum_cons, List.length_cons] at *
    have e : (a+rs.sum)^2 = a^2 + rs.sum^2 + 2*a*rs.sum := by ring
    have d : (a+rs.sum)^2 - (a^2 + (List.map (fun a : ℕ => a^2) rs).sum) =
        rs.sum^2 - (List.map (fun a : ℕ => a^2) rs).sum + 2*a*rs.sum := by omega
    have hsq : 1 ≤ a^2 := Nat.one_le_pow 2 a ha
    have j : rs.length ≤ (rs.sum^2 - (List.map (fun a : ℕ => a^2) rs).sum)*h + 2*a*rs.sum*h := by
      by_cases hz : rs.sum = 0
      · simp_all
      · have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ha) (Nat.pos_of_ne_zero hz)) hh
        omega
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · rw [d, add_mul]
      omega
    · simp only [moduliDim, Nat.add_sub_cancel] at hm ⊢
      rw [hm, add_mul]
      omega
    · simp only [fixedDetDim, Nat.add_sub_cancel] at *
      rw [add_mul, add_mul]
      have H := Nat.sub_add_cancel hsq
      have H' := congrArg (fun n : ℕ => n*h) H
      rw [add_mul, one_mul] at H'
      omega

private theorem lower (h : ℕ) (hh : 0 < h) (rs : List ℕ) (hl : 2 ≤ rs.length)
    (hp : ∀ a ∈ rs, 1 ≤ a) :
    ssCodim rs.sum 1 (h+1) ≤ polyStratumCodim rs (h+1) ∧
      (polyStratumCodim rs (h+1) = ssCodim rs.sum 1 (h+1) ↔
        rs = [1, rs.sum-1] ∨ rs = [rs.sum-1, 1]) := by
  obtain _ | ⟨a, _ | ⟨b, rs⟩⟩ := rs <;> simp at hl
  have ha : 1 ≤ a := hp a (by simp)
  have hb : 1 ≤ b := hp b (by simp)
  obtain ⟨hs, hn, hc, _, _⟩ := poly rs h hh (fun c hc => hp c (by simp [hc]))
  obtain ⟨hu, hv, he⟩ := cross a (b+rs.sum) h ha (by omega) hh
  have E : (a+(b+rs.sum))^2 = a^2 + (b^2 + rs.sum^2) + 2*a*(b+rs.sum) + 2*b*rs.sum := by ring
  have D : (a+(b+rs.sum))^2 - (a^2+(b^2+sumSq rs)) =
      (rs.sum^2 - sumSq rs) + 2*a*(b+rs.sum) + 2*b*rs.sum := by omega
  simp only [ssCodim, polyStratumCodim, sumSq, List.map_cons, List.sum_cons, List.length_cons,
    Nat.add_sub_cancel, mul_one] at *
  rw [D]
  simp only [add_mul]
  cases rs with
  | nil =>
    simp at *
    constructor
    · omega
    · have hbase : 0 < 2*(a+b-1)*h := Nat.mul_pos (by omega) hh
      have he' : (2*(a+b-1)*h = 2*a*b*h ↔ a = 1 ∨ b = 1) := by
        simpa [hh.ne'] using he
      rw [show (2*a*b*h-1 = 2*(a+b-1)*h-1) ↔ 2*(a+b-1)*h = 2*a*b*h by omega, he']
      constructor
      · rintro (rfl | rfl) <;> simp <;> omega
      · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> simp
  | cons c rs =>
    have hz : 0 < (c::rs).sum := by
      have := hp c (by simp)
      simp only [List.sum_cons]
      omega
    have hm : 2 ≤ 2*b*(c::rs).sum*h := by
      have := Nat.mul_pos (Nat.mul_pos hb hz) hh
      calc
        2 ≤ 2*(b*(c::rs).sum*h) := by omega
        _ = _ := by ring
    have ht : (c::rs).length ≤ (c::rs).sum := hn
    have hprod : (c::rs).sum ≤ b*(c::rs).sum*h := by
      calc
        _ = 1*(c::rs).sum*1 := by simp
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) hh
    have htw : 2*b*(c::rs).sum*h = 2*(b*(c::rs).sum*h) := by ring
    have hstrict : 2*(a+(b+(c::rs).sum)-1)*h-1 <
        ((c::rs).sum^2 - (List.map (fun a : ℕ => a^2) (c::rs)).sum)*h +
          2*a*(b+(c::rs).sum)*h + 2*b*(c::rs).sum*h - ((c::rs).length+1) := by omega
    exact ⟨hstrict.le, iff_of_false hstrict.ne' (by simp)⟩

theorem OMA.solution : type_of% @OMA.S_mo_404698.main := by
  refine ⟨?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · intro g r k hg hr hk hkr
    let b := r-k
    let h := g-1
    have H : g = h+1 := by dsimp [h]; omega
    have R : r = k+b := by dsimp [b]; omega
    have hb : 0 < b := by dsimp [b]; omega
    have hh : 0 < h := by dsimp [h]; omega
    have K : r-b = k := by omega
    have e : r^2*h = k^2*h+b^2*h+2*k*b*h := by rw [R]; ring
    have e' : 2*b*k*h = 2*k*b*h := by ring
    have hk' := Nat.sub_add_cancel (Nat.one_le_pow 2 k hk)
    have hb' := Nat.sub_add_cancel (Nat.one_le_pow 2 b hb)
    have hr' := Nat.sub_add_cancel (Nat.one_le_pow 2 r (by omega : 1 ≤ r))
    have hk'' := congrArg (fun n : ℕ => n*h) hk'
    have hb'' := congrArg (fun n : ℕ => n*h) hb'
    have hr'' := congrArg (fun n : ℕ => n*h) hr'
    simp only [add_mul, one_mul] at hk'' hb'' hr''
    have hc : 2 ≤ 2*k*b*h := by
      have := Nat.mul_pos (Nat.mul_pos hk hb) hh
      rw [show 2*k*b*h = 2*(k*b*h) by ring]
      omega
    simp only [splitStratumDim, moduliDim, fixedDetSplitDim, fixedDetDim, ssCodim,
      H, Nat.add_sub_cancel]
    change k^2*h+1+(b^2*h+1)+(2*k*b*h-1) = r^2*h+1 ∧
      (k^2-1)*h+(b^2-1)*h+(h+1)+(2*k*b*h-1) = (r^2-1)*h ∧
      (2*k*b*h-1 = 2*b*(r-b)*h-1) ∧ 1 ≤ 2*k*b*h-1
    rw [K, e']
    omega
  · intro g rs hg hl hp
    let h := g-1
    have H : g = h+1 := by dsimp [h]; omega
    have hh : 0 < h := by dsimp [h]; omega
    obtain ⟨hs, hn, hc, hm, hf⟩ := poly rs h hh hp
    have E := congrArg (fun n : ℕ => n*h) (Nat.sub_add_cancel hs)
    rw [add_mul] at E
    have hr := Nat.sub_add_cancel (Nat.one_le_pow 2 rs.sum (by omega : 1 ≤ rs.sum))
    have hr' := congrArg (fun n : ℕ => n*h) hr
    rw [add_mul, one_mul] at hr'
    have hl' := congrArg (fun n : ℕ => n*h) (Nat.sub_add_cancel (by omega : 1 ≤ rs.length))
    rw [add_mul, one_mul] at hl'
    rw [H]
    refine ⟨?_, ?_, lower h hh rs hl hp⟩
    · simp only [hm, polyStratumCodim, moduliDim, Nat.add_sub_cancel]
      omega
    · simp only [polyFixedDetDim, fixedDetDim, polyStratumCodim, Nat.add_sub_cancel, mul_add, mul_one]
      simp only [fixedDetDim, Nat.add_sub_cancel] at hf
      omega
  · intro g r k hg hr hk ht
    unfold ssCodim
    have H : 2 ≤ (k*(r-k))*(g-1) := by
      calc
        _ = 1*1*2 := by decide
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hk (by omega)) (by omega)
    rw [show 2*k*(r-k)*(g-1) = 2*(k*(r-k)*(g-1)) by ring]
    omega
  · intro r k hr hk ht
    unfold ssCodim
    simp only [Nat.reduceSub, mul_one]
    have H : 2 ≤ k*(r-k) := by
      by_cases hk' : 2 ≤ k
      · simpa using Nat.mul_le_mul hk' (show 1 ≤ r-k by omega)
      · simpa using Nat.mul_le_mul hk (show 2 ≤ r-k by omega)
    rw [show 2*k*(r-k) = 2*(k*(r-k)) by ring]
    omega
  · intro r d hr
    let q := Nat.gcd r d.natAbs
    let m := r/q
    let n := d.natAbs/q
    change (∀ k, (∃ d₁, sameSlope r d k d₁) ↔ m ∣ k) ∧ _
    have hq : 0 < q := Nat.gcd_pos_of_pos_left _ (by omega)
    have R : m*q = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r d.natAbs)
    have D : n*q = d.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_right r d.natAbs)
    have hm : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e, zero_mul] at R
      omega
    have dvdR : m ∣ r := ⟨q, R.symm⟩
    have slope (k : ℕ) : (∃ d₁, sameSlope r d k d₁) ↔ m ∣ k := by
      have E : (r : ℤ) ∣ d * (k : ℤ) ↔ m ∣ k := by
        rw [← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast,
          Int.natCast_dvd_natCast, ← R, ← D]
        rw [show n*q*k = (n*k)*q by ring, Nat.mul_dvd_mul_iff_right hq]
        exact (Nat.coprime_div_gcd_div_gcd hq).dvd_mul_left
      rw [← E]
      constructor
      · rintro ⟨d₁, e⟩
        exact ⟨d₁, by simpa [sameSlope, mul_comm] using e.symm⟩
      · rintro ⟨d₁, e⟩
        exact ⟨d₁, by simpa [sameSlope, mul_comm] using e.symm⟩
    refine ⟨slope, ?_, ?_, ?_⟩
    · intro hc k d₁ hk hkr he
      have H := (slope k).mp ⟨d₁, he⟩
      have hq1 : q = 1 := hc
      have : m = r := by simpa [hq1] using R
      exact (Nat.not_le_of_gt hkr) (this ▸ Nat.le_of_dvd hk H)
    · change 2 ≤ q ↔ _
      constructor
      · intro h
        have H := Nat.mul_le_mul_left m h
        refine ⟨m, hm, by rw [← R]; omega, (slope m).mpr (dvd_refl _)⟩
      · rintro ⟨k, hk, hkr, d₁, h⟩
        have H := Nat.le_of_dvd hk ((slope k).mp ⟨d₁,h⟩)
        by_contra hn
        have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at R
        omega
    · intro k d₁ g hk hkr he hg
      have H := (slope k).mp ⟨d₁, he⟩
      have A := Nat.le_of_dvd hk H
      have B := Nat.le_of_dvd (show 0 < r-k by omega) (Nat.dvd_sub dvdR H)
      have C : m*(r-m) ≤ k*(r-k) := by
        have E : r-m = (r-k)+(k-m) := by omega
        have F : r-k = m+(r-k-m) := by omega
        have K : k = m+(k-m) := by omega
        calc
          m*(r-m) = m*(r-k)+(k-m)*m := by rw [E]; ring
          _ ≤ m*(r-k)+(k-m)*(r-k) := Nat.add_le_add_left (Nat.mul_le_mul_left _ B) _
          _ = k*(r-k) := by rw [← add_mul, ← K]
      unfold ssCodim
      exact Nat.sub_le_sub_right
        (by simpa only [mul_assoc] using Nat.mul_le_mul_right (g-1) (Nat.mul_le_mul_left 2 C)) 1
  · intro k _ V _ _ _ deg add stable
    have bij (f : V →ₗ[k] V) (hf : f ≠ 0) : Function.Bijective f := by
      have inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot]
        by_contra hk
        have hr : LinearMap.range f ≠ ⊤ := by
          intro e
          exact hk (LinearMap.ker_eq_bot.mpr
            (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp e)))
        have A := stable (LinearMap.ker f) hk (LinearMap.ker_eq_top.not.mpr hf)
        have B := stable (LinearMap.range f) (LinearMap.range_eq_bot.not.mpr hf) hr
        have C : (Module.finrank k (LinearMap.range f) : ℤ) +
            (Module.finrank k (LinearMap.ker f) : ℤ) = Module.finrank k V := by
          exact_mod_cast f.finrank_range_add_finrank_ker
        have H := congrArg (fun t : ℤ => t * (Module.finrank k V : ℤ)) (add f)
        have J := congrArg (fun t : ℤ => deg ⊤ * t) C
        simp only [add_mul] at H
        simp only [mul_add] at J
        linarith
      exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
    refine ⟨bij, ?_⟩
    intro halg hdim f
    letI := halg
    letI := Module.nontrivial_of_finrank_pos hdim
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hc
    refine ⟨c, sub_eq_zero.mp ?_⟩
    by_contra hn
    exact hc (LinearMap.ker_eq_bot.mpr (bij _ hn).1)
