import OMAStatements.S_mo_379190
import Mathlib

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_379190.main := by
  intro R _ M A _ _ _ _ P _ _ dP εP hεP_surj hP_exact0 hP_exact Q _ _ hQ_proj dh dv εQ
    hεQ_surj hQ_exact0 hQ_exact hdh2 hdv2 hcomm hεQ_comm
    dTotQ εTot dvK dhK dTotK filt coh Hcol0 HcolS HTot0 HTotS dHomTot HExtTot0 HExtTotS
  let Idx (n : ℕ) := { pq : ℕ × ℕ // pq.1 + pq.2 = n }
  let TotQ (n : ℕ) := ∀ s : Idx n, Q s.1.1 s.1.2
  let K (p q : ℕ) := Q p q →ₗ[R] A
  let TotK (n : ℕ) := ∀ s : Idx n, K s.1.1 s.1.2
  -- Helper: single-component element of TotQ n
  let singleQ {n : ℕ} (p0 q0 : ℕ) (h0 : p0 + q0 = n) (u : Q p0 q0) : TotQ n :=
    fun s =>
      if h : s.1 = (p0, q0) then
        (by rw [h] : Q s.1.1 s.1.2 = Q p0 q0) ▸ u
      else 0
  have hsingleQ_self : ∀ {n p0 q0 : ℕ} (h0 : p0 + q0 = n) (u : Q p0 q0),
      singleQ p0 q0 h0 u ⟨(p0, q0), h0⟩ = u := by
    intro n p0 q0 h0 u; simp [singleQ]
  have hsingleQ_ne : ∀ {n p0 q0 : ℕ} (h0 : p0 + q0 = n) (s : Idx n) (u : Q p0 q0),
      s.1.1 ≠ p0 → singleQ p0 q0 h0 u s = 0 := by
    intro n p0 q0 h0 s u hne
    have : s.1 ≠ (p0, q0) := fun h => hne (congrArg Prod.fst h)
    simp [singleQ, this]
  have hsingleQ_add : ∀ {n p0 q0 : ℕ} (h0 : p0 + q0 = n) (u v : Q p0 q0),
      singleQ p0 q0 h0 (u + v) = singleQ p0 q0 h0 u + singleQ p0 q0 h0 v := by
    intro n p0 q0 h0 u v; funext ⟨⟨p, q⟩, hpq⟩
    change singleQ p0 q0 h0 (u + v) ⟨(p, q), hpq⟩ =
      singleQ p0 q0 h0 u ⟨(p, q), hpq⟩ + singleQ p0 q0 h0 v ⟨(p, q), hpq⟩
    by_cases h : (p, q) = (p0, q0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [singleQ, ↓reduceDIte]
    · simp only [singleQ, h, ↓reduceDIte, add_zero]
  have hsingleQ_smul : ∀ {n p0 q0 : ℕ} (h0 : p0 + q0 = n) (r : R) (u : Q p0 q0),
      singleQ p0 q0 h0 (r • u) = r • singleQ p0 q0 h0 u := by
    intro n p0 q0 h0 r u; funext ⟨⟨p, q⟩, hpq⟩
    change singleQ p0 q0 h0 (r • u) ⟨(p, q), hpq⟩ = r • singleQ p0 q0 h0 u ⟨(p, q), hpq⟩
    by_cases h : (p, q) = (p0, q0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [singleQ, ↓reduceDIte]
    · simp only [singleQ, h, ↓reduceDIte, smul_zero]
  -- Helper: single-component element of TotK n
  let singleK {n : ℕ} (p0 q0 : ℕ) (h0 : p0 + q0 = n) (f : K p0 q0) : TotK n :=
    fun s =>
      if h : s.1 = (p0, q0) then
        (by rw [h] : K s.1.1 s.1.2 = K p0 q0) ▸ f
      else 0
  have hsingleK_self : ∀ {n p0 q0 : ℕ} (h0 : p0 + q0 = n) (f : K p0 q0),
      singleK p0 q0 h0 f ⟨(p0, q0), h0⟩ = f := by
    intro n p0 q0 h0 f; simp [singleK]
  have hsingleK_ne : ∀ {n p0 q0 : ℕ} (h0 : p0 + q0 = n) (s : Idx n) (f : K p0 q0),
      s.1.1 ≠ p0 → singleK p0 q0 h0 f s = 0 := by
    intro n p0 q0 h0 s f hne
    have : s.1 ≠ (p0, q0) := fun h => hne (congrArg Prod.fst h)
    simp [singleK, this]
  have hsingleK_add : ∀ {n p0 q0 : ℕ} (h0 : p0 + q0 = n) (f g : K p0 q0),
      singleK p0 q0 h0 (f + g) = singleK p0 q0 h0 f + singleK p0 q0 h0 g := by
    intro n p0 q0 h0 f g; funext ⟨⟨p, q⟩, hpq⟩
    change singleK p0 q0 h0 (f + g) ⟨(p, q), hpq⟩ =
      singleK p0 q0 h0 f ⟨(p, q), hpq⟩ + singleK p0 q0 h0 g ⟨(p, q), hpq⟩
    by_cases h : (p, q) = (p0, q0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [singleK, ↓reduceDIte]
    · simp only [singleK, h, ↓reduceDIte, add_zero]
  have hsingleK_smul : ∀ {n p0 q0 : ℕ} (h0 : p0 + q0 = n) (r : R) (f : K p0 q0),
      singleK p0 q0 h0 (r • f) = r • singleK p0 q0 h0 f := by
    intro n p0 q0 h0 r f; funext ⟨⟨p, q⟩, hpq⟩
    change singleK p0 q0 h0 (r • f) ⟨(p, q), hpq⟩ = r • singleK p0 q0 h0 f ⟨(p, q), hpq⟩
    by_cases h : (p, q) = (p0, q0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [singleK, ↓reduceDIte]
    · simp only [singleK, h, ↓reduceDIte, smul_zero]
  -- Basic double-complex relations on K
  have hdhK2 : ∀ p q, (dhK (p + 1) q).comp (dhK p q) = 0 := by
    intro p q; ext f x
    change f (dh p q (dh (p + 1) q x)) = 0
    have h := LinearMap.congr_fun (hdh2 p q) x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [h, map_zero]
  have hdvK2 : ∀ p q, (dvK p (q + 1)).comp (dvK p q) = 0 := by
    intro p q; ext f x
    change f (dv p q (dv p (q + 1) x)) = 0
    have h := LinearMap.congr_fun (hdv2 p q) x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [h, map_zero]
  have hcommK : ∀ p q, (dvK (p + 1) q).comp (dhK p q) = (dhK p (q + 1)).comp (dvK p q) := by
    intro p q; ext f x
    change f (dh p q (dv (p + 1) q x)) = f (dv p q (dh p (q + 1) x))
    exact congrArg f (LinearMap.congr_fun (hcomm p q) x)
  -- εTot ∘ dTotQ 0 = 0 and dTotQ^2 = 0
  have hεTot_d0 : εTot.comp (dTotQ 0) = 0 := by
    ext x
    change εP (εQ 0 (dh 0 0 (x ⟨(1, 0), rfl⟩) + (-1 : R) ^ 0 • dv 0 0 (x ⟨(0, 1), rfl⟩))) = 0
    rw [pow_zero, one_smul, map_add, map_add]
    have h1 : εQ 0 (dh 0 0 (x ⟨(1, 0), rfl⟩)) = dP 0 (εQ 1 (x ⟨(1, 0), rfl⟩)) :=
      (LinearMap.congr_fun (hεQ_comm 0) (x ⟨(1, 0), rfl⟩)).symm
    have h2 : εQ 0 (dv 0 0 (x ⟨(0, 1), rfl⟩)) = 0 := by
      have hm : dv 0 0 (x ⟨(0, 1), rfl⟩) ∈ LinearMap.range (dv 0 0) := ⟨x ⟨(0, 1), rfl⟩, rfl⟩
      rwa [hQ_exact0 0, LinearMap.mem_ker] at hm
    rw [h1, h2, map_zero, add_zero]
    have hm : dP 0 (εQ 1 (x ⟨(1, 0), rfl⟩)) ∈ LinearMap.range (dP 0) :=
      ⟨εQ 1 (x ⟨(1, 0), rfl⟩), rfl⟩
    rw [hP_exact0, LinearMap.mem_ker] at hm
    exact hm
  have hdTotQ2 : ∀ n, (dTotQ n).comp (dTotQ (n + 1)) = 0 := by
    intro n; ext x ⟨⟨p, q⟩, hpq⟩
    change dh p q (dh (p + 1) q (x ⟨(p + 2, q), by dsimp; omega⟩) +
        (-1 : R) ^ (p + 1) • dv (p + 1) q (x ⟨(p + 1, q + 1), by dsimp; omega⟩)) +
      (-1 : R) ^ p • dv p q (dh p (q + 1) (x ⟨(p + 1, q + 1), by dsimp; omega⟩) +
        (-1 : R) ^ p • dv p (q + 1) (x ⟨(p, q + 2), by dsimp; omega⟩)) = 0
    rw [map_add, map_smul, map_add, map_smul, smul_add, smul_smul]
    have hh : dh p q (dh (p + 1) q (x ⟨(p + 2, q), by dsimp; omega⟩)) = 0 :=
      LinearMap.congr_fun (hdh2 p q) _
    have hv : dv p q (dv p (q + 1) (x ⟨(p, q + 2), by dsimp; omega⟩)) = 0 :=
      LinearMap.congr_fun (hdv2 p q) _
    have hc : dh p q (dv (p + 1) q (x ⟨(p + 1, q + 1), by dsimp; omega⟩)) =
        dv p q (dh p (q + 1) (x ⟨(p + 1, q + 1), by dsimp; omega⟩)) :=
      LinearMap.congr_fun (hcomm p q) _
    rw [hh, hv, smul_zero, zero_add, add_zero, hc, pow_succ, mul_neg_one, neg_smul,
      neg_add_cancel]
  -- (1) Projectivity of TotQ n
  have hTotQ_proj : ∀ n, Module.Projective R (∀ s : Idx n, Q s.1.1 s.1.2) := by
    intro n
    refine Module.Projective.of_lifting_property' fun {E X} _ _ _ _ f g hf => ?_
    have hlift : ∀ i : Fin (n + 1),
        ∃ h : Q i.val (n - i.val) →ₗ[R] E,
          f.comp h = g.comp
            { toFun := singleQ i.val (n - i.val) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt))
              map_add' := hsingleQ_add (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt))
              map_smul' := hsingleQ_smul (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)) } := fun i => by
      have := hQ_proj i.val (n - i.val)
      let incl : Q i.val (n - i.val) →ₗ[R] TotQ n :=
        { toFun := singleQ i.val (n - i.val) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt))
          map_add' := hsingleQ_add (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt))
          map_smul' := hsingleQ_smul (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)) }
      exact Module.projective_lifting_property f (g.comp incl) hf
    choose h hh using hlift
    refine ⟨{ toFun := fun x => ∑ i : Fin (n + 1), h i (x ⟨(i.val, n - i.val), by dsimp; omega⟩)
              map_add' := fun x y => by
                simp_rw [Pi.add_apply, map_add]; exact Finset.sum_add_distrib
              map_smul' := fun r x => by
                simp_rw [Pi.smul_apply, map_smul]; exact (Finset.smul_sum ..).symm }, ?_⟩
    apply LinearMap.ext; intro x
    change f (∑ i : Fin (n + 1), h i (x ⟨(i.val, n - i.val), by dsimp; omega⟩)) = g x
    rw [map_sum]
    have hsum : ∑ i : Fin (n + 1), f (h i (x ⟨(i.val, n - i.val), by dsimp; omega⟩)) =
        ∑ i : Fin (n + 1), g (singleQ i.val (n - i.val) (by omega) (x ⟨(i.val, n - i.val), by dsimp; omega⟩)) :=
      Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hh i) _
    rw [hsum, ← map_sum]
    congr 1; funext ⟨⟨p, q⟩, hpq⟩
    rw [Finset.sum_apply]
    let ip : Fin (n + 1) := ⟨p, by dsimp at hpq; omega⟩
    rw [Finset.sum_eq_single ip]
    · dsimp only [ip]
      have hq : n - p = q := by dsimp at hpq; omega
      subst hq; exact hsingleQ_self hpq _
    · intro i _ hi
      exact hsingleQ_ne (by omega) ⟨(p, q), hpq⟩ _ (fun heq => hi (Fin.ext heq.symm))
    · intro hm; exact absurd (Finset.mem_univ ip) hm
  -- (2) Surjectivity of εTot
  have hεTot_surj : Function.Surjective εTot := by
    intro m
    obtain ⟨p0, hp0⟩ := hεP_surj m
    obtain ⟨q0, hq0⟩ := hεQ_surj 0 p0
    refine ⟨singleQ 0 0 rfl q0, ?_⟩
    change εP (εQ 0 (singleQ 0 0 rfl q0 ⟨(0, 0), rfl⟩)) = m
    rw [hsingleQ_self, hq0, hp0]
  -- (3) Exactness at TotQ 0
  have hTotQ_exact0 : LinearMap.range (dTotQ 0) = LinearMap.ker εTot := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact LinearMap.congr_fun hεTot_d0 y
    · intro x hx
      have h0 : εP (εQ 0 (x ⟨(0, 0), rfl⟩)) = 0 := hx
      have hm1 : εQ 0 (x ⟨(0, 0), rfl⟩) ∈ LinearMap.range (dP 0) := by rwa [hP_exact0]
      obtain ⟨p1, hp1⟩ := hm1
      obtain ⟨y10, hy10⟩ := hεQ_surj 1 p1
      have hker0 : x ⟨(0, 0), rfl⟩ - dh 0 0 y10 ∈ LinearMap.ker (εQ 0) := by
        change εQ 0 (x ⟨(0, 0), rfl⟩ - dh 0 0 y10) = 0
        rw [map_sub]
        have hc := LinearMap.congr_fun (hεQ_comm 0) y10
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, hy10, hp1, sub_self]
      rw [← hQ_exact0 0] at hker0
      obtain ⟨y01, hy01⟩ := hker0
      refine ⟨singleQ 1 0 rfl y10 + singleQ 0 1 rfl y01, ?_⟩
      funext ⟨⟨p, q⟩, hpq⟩
      have hp0 : p = 0 := by dsimp at hpq; omega
      have hq0 : q = 0 := by dsimp at hpq; omega
      subst hp0; subst hq0
      change dh 0 0 (singleQ 1 0 rfl y10 ⟨(1, 0), rfl⟩ + singleQ 0 1 rfl y01 ⟨(1, 0), rfl⟩) +
        (-1 : R) ^ 0 • dv 0 0 (singleQ 1 0 rfl y10 ⟨(0, 1), rfl⟩ +
          singleQ 0 1 rfl y01 ⟨(0, 1), rfl⟩) = x ⟨(0, 0), rfl⟩
      rw [show singleQ 1 0 rfl y10 ⟨(1, 0), rfl⟩ = y10 from hsingleQ_self rfl y10,
        show singleQ 0 1 rfl y01 ⟨(1, 0), rfl⟩ = 0 from
          hsingleQ_ne (n := 1) (p0 := 0) (q0 := 1) rfl ⟨(1, 0), rfl⟩ y01 (by decide),
        show singleQ 1 0 rfl y10 ⟨(0, 1), rfl⟩ = 0 from
          hsingleQ_ne (n := 1) (p0 := 1) (q0 := 0) rfl ⟨(0, 1), rfl⟩ y10 (by decide),
        show singleQ 0 1 rfl y01 ⟨(0, 1), rfl⟩ = y01 from hsingleQ_self rfl y01]
      simp only [add_zero, zero_add, pow_zero, one_smul, hy01, add_sub_cancel]
  -- (4) Exactness at TotQ (n+1) via downward staircase induction
  have hTotQ_exact : ∀ n, LinearMap.range (dTotQ (n + 1)) = LinearMap.ker (dTotQ n) := by
    intro n
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact LinearMap.congr_fun (hdTotQ2 n) y
    · intro x hx
      have hbot : dP n (εQ (n + 1) (x ⟨(n + 1, 0), rfl⟩)) = 0 := by
        have hc := LinearMap.congr_fun (hεQ_comm n) (x ⟨(n + 1, 0), rfl⟩)
        simp only [LinearMap.comp_apply] at hc
        rw [hc]
        have hd := congrFun hx ⟨(n, 0), by omega⟩
        change dh n 0 (x ⟨(n + 1, 0), rfl⟩) + (-1 : R) ^ n • dv n 0 (x ⟨(n, 1), rfl⟩) = 0 at hd
        have heq : dh n 0 (x ⟨(n + 1, 0), rfl⟩) = -((-1 : R) ^ n • dv n 0 (x ⟨(n, 1), rfl⟩)) :=
          eq_neg_of_add_eq_zero_left hd
        rw [heq, map_neg, map_smul]
        have hm : dv n 0 (x ⟨(n, 1), rfl⟩) ∈ LinearMap.range (dv n 0) := ⟨x ⟨(n, 1), rfl⟩, rfl⟩
        rw [hQ_exact0 n, LinearMap.mem_ker] at hm
        rw [hm, smul_zero, neg_zero]
      have hmemP : εQ (n + 1) (x ⟨(n + 1, 0), rfl⟩) ∈ LinearMap.range (dP (n + 1)) := by
        rwa [hP_exact n]
      obtain ⟨p_top, hp_top⟩ := hmemP
      obtain ⟨y_top, hy_top⟩ := hεQ_surj (n + 2) p_top
      let y0 : TotQ (n + 2) := singleQ (n + 2) 0 rfl y_top
      let x0 : TotQ (n + 1) := x - dTotQ (n + 1) y0
      have hx0_ker : dTotQ n x0 = 0 := by
        change dTotQ n (x - dTotQ (n + 1) y0) = 0
        rw [map_sub, hx, ← LinearMap.comp_apply, hdTotQ2 n, LinearMap.zero_apply, sub_zero]
      have hx0_ε : x0 ⟨(n + 1, 0), rfl⟩ ∈ LinearMap.ker (εQ (n + 1)) := by
        change εQ (n + 1) (x ⟨(n + 1, 0), rfl⟩ -
          (dh (n + 1) 0 (y0 ⟨(n + 2, 0), rfl⟩) +
            (-1 : R) ^ (n + 1) • dv (n + 1) 0 (y0 ⟨(n + 1, 1), rfl⟩))) = 0
        rw [show y0 ⟨(n + 2, 0), rfl⟩ = y_top from hsingleQ_self rfl y_top,
          show y0 ⟨(n + 1, 1), rfl⟩ = 0 from
            hsingleQ_ne (n := n + 2) (p0 := n + 2) (q0 := 0) rfl ⟨(n + 1, 1), rfl⟩ y_top (by dsimp; omega)]
        simp only [map_zero, smul_zero, add_zero, map_sub]
        have hc := LinearMap.congr_fun (hεQ_comm (n + 1)) y_top
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, hy_top, hp_top, sub_self]
      rw [← hQ_exact0 (n + 1)] at hx0_ε
      obtain ⟨y1v, hy1v⟩ := hx0_ε
      let y1 : TotQ (n + 2) := singleQ (n + 1) 1 rfl ((-1 : R) ^ (n + 1) • y1v)
      let x1 : TotQ (n + 1) := x0 - dTotQ (n + 1) y1
      have hx1_ker : dTotQ n x1 = 0 := by
        change dTotQ n (x0 - dTotQ (n + 1) y1) = 0
        rw [map_sub, hx0_ker, ← LinearMap.comp_apply, hdTotQ2 n, LinearMap.zero_apply, sub_zero]
      have hx1_zero : ∀ s : Idx (n + 1), n + 1 ≤ s.1.1 → x1 s = 0 := by
        rintro ⟨⟨p, q⟩, hpq⟩ hp
        have hp' : p = n + 1 := by dsimp at hpq hp; omega
        have hq' : q = 0 := by dsimp at hpq hp; omega
        subst hp'; subst hq'
        change x0 ⟨(n + 1, 0), rfl⟩ -
          (dh (n + 1) 0 (y1 ⟨(n + 2, 0), rfl⟩) +
            (-1 : R) ^ (n + 1) • dv (n + 1) 0 (y1 ⟨(n + 1, 1), rfl⟩)) = 0
        rw [show y1 ⟨(n + 2, 0), rfl⟩ = 0 from
            hsingleQ_ne (n := n + 2) (p0 := n + 1) (q0 := 1) rfl ⟨(n + 2, 0), rfl⟩ _ (by dsimp; omega),
          show y1 ⟨(n + 1, 1), rfl⟩ = (-1 : R) ^ (n + 1) • y1v from hsingleQ_self rfl _,
          map_zero, zero_add, map_smul, smul_smul, ← mul_pow,
          show (-1 : R) * (-1) = 1 by ring, one_pow, one_smul, hy1v, sub_self]
      have hstair : ∀ k : ℕ, k ≤ n + 1 →
          ∀ z : TotQ (n + 1), dTotQ n z = 0 →
          (∀ s : Idx (n + 1), k ≤ s.1.1 → z s = 0) →
          z ∈ LinearMap.range (dTotQ (n + 1)) := by
        intro k
        induction k with
        | zero =>
          intro _ z _ hz
          refine ⟨0, ?_⟩
          rw [map_zero]
          funext s
          exact (hz s (Nat.zero_le _)).symm
        | succ k ih =>
          intro hk z hz_ker hz_hi
          let q0 := n - k
          have hkq0 : k + (q0 + 1) = n + 1 := by omega
          have hdv_z : dv k q0 (z ⟨(k, q0 + 1), hkq0⟩) = 0 := by
            have hd := congrFun hz_ker ⟨(k, q0), by dsimp; omega⟩
            change dh k q0 (z ⟨(k + 1, q0), by dsimp; omega⟩) +
              (-1 : R) ^ k • dv k q0 (z ⟨(k, q0 + 1), hkq0⟩) = 0 at hd
            rw [hz_hi ⟨(k + 1, q0), by dsimp; omega⟩ (Nat.le_refl _), map_zero, zero_add] at hd
            have := congrArg (fun u => (-1 : R) ^ k • u) hd
            rw [smul_smul, ← mul_pow, show (-1 : R) * (-1) = 1 by ring, one_pow, one_smul,
              smul_zero] at this
            exact this
          have hmemQ : z ⟨(k, q0 + 1), hkq0⟩ ∈ LinearMap.range (dv k (q0 + 1)) := by
            rw [hQ_exact k q0]
            exact hdv_z
          obtain ⟨w, hw⟩ := hmemQ
          let yw : TotQ (n + 2) := singleQ k (q0 + 2) (by omega) ((-1 : R) ^ k • w)
          let z' : TotQ (n + 1) := z - dTotQ (n + 1) yw
          have hz'_ker : dTotQ n z' = 0 := by
            change dTotQ n (z - dTotQ (n + 1) yw) = 0
            rw [map_sub, hz_ker, ← LinearMap.comp_apply, hdTotQ2 n, LinearMap.zero_apply, sub_zero]
          have hz'_hi : ∀ s : Idx (n + 1), k ≤ s.1.1 → z' s = 0 := by
            rintro ⟨⟨p, q⟩, hpq⟩ hp
            by_cases hpk : p = k
            · have hqeq : q = q0 + 1 := by dsimp at hpq; omega
              subst hpk; subst hqeq
              change z ⟨(p, q0 + 1), hkq0⟩ -
                (dh p (q0 + 1) (yw ⟨(p + 1, q0 + 1), by dsimp; omega⟩) +
                  (-1 : R) ^ p • dv p (q0 + 1) (yw ⟨(p, q0 + 2), by dsimp; omega⟩)) = 0
              have hyw_ne : yw ⟨(p + 1, q0 + 1), by dsimp; omega⟩ = 0 :=
                hsingleQ_ne (n := n + 2) (p0 := p) (q0 := q0 + 2) (by omega)
                  ⟨(p + 1, q0 + 1), by dsimp; omega⟩ _ (by dsimp; omega)
              have hyw_self : yw ⟨(p, q0 + 2), by dsimp; omega⟩ = (-1 : R) ^ p • w := by
                dsimp only [yw]
                exact hsingleQ_self (n := n + 2) (p0 := p) (q0 := q0 + 2) (by omega) _
              rw [hyw_ne, hyw_self]
              simp only [map_zero, zero_add, map_smul, smul_smul, ← mul_pow,
                show (-1 : R) * (-1) = 1 by ring, one_pow, one_smul, hw, sub_self]
            · have hp_gt : k + 1 ≤ p := by dsimp at hp; omega
              change z ⟨(p, q), hpq⟩ -
                (dh p q (yw ⟨(p + 1, q), by dsimp; omega⟩) +
                  (-1 : R) ^ p • dv p q (yw ⟨(p, q + 1), by dsimp; omega⟩)) = 0
              rw [hz_hi ⟨(p, q), hpq⟩ hp_gt,
                show yw ⟨(p + 1, q), by dsimp; omega⟩ = 0 from
                  hsingleQ_ne (by omega) ⟨(p + 1, q), by dsimp; omega⟩ _ (by dsimp; omega),
                show yw ⟨(p, q + 1), by dsimp; omega⟩ = 0 from
                  hsingleQ_ne (by omega) ⟨(p, q + 1), by dsimp; omega⟩ _ (by dsimp; omega),
                map_zero, map_zero, smul_zero, add_zero, sub_self]
          obtain ⟨yrest, hyrest⟩ := ih (by omega) z' hz'_ker hz'_hi
          refine ⟨yrest + yw, ?_⟩
          rw [map_add, hyrest]
          simp [z']
      obtain ⟨yrest, hyrest⟩ := hstair (n + 1) (le_refl _) x1 hx1_ker hx1_zero
      refine ⟨yrest + y1 + y0, ?_⟩
      rw [map_add, map_add, hyrest]
      simp [x1, x0]
  -- (6) Explicit linear equivalence eHom : TotK n ≃ₗ[R] (TotQ n →ₗ[R] A)
  let eHom (n : ℕ) : TotK n ≃ₗ[R] (TotQ n →ₗ[R] A) :=
    { toFun := fun f =>
        { toFun := fun x => ∑ i : Fin (n + 1),
            f ⟨(i.val, n - i.val), by dsimp; omega⟩ (x ⟨(i.val, n - i.val), by dsimp; omega⟩)
          map_add' := fun x y => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ =>
              map_add (f ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)
                (x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)
                (y ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)
          map_smul' := fun r x => by
            change (∑ i : Fin (n + 1),
              f ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩
                (r • x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)) =
              r • ∑ i : Fin (n + 1),
                f ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩
                  (x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ =>
              map_smul (f ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩) r
                (x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩) }
      invFun := fun φ s =>
        { toFun := fun u => φ (singleQ s.1.1 s.1.2 s.2 u)
          map_add' := fun u v => by rw [hsingleQ_add s.2, map_add]
          map_smul' := fun r u => by rw [hsingleQ_smul s.2, map_smul]; rfl }
      left_inv := fun f => by
        funext ⟨⟨p, q⟩, hpq⟩; ext u
        change ∑ i : Fin (n + 1),
          f ⟨(i.val, n - i.val), by dsimp; omega⟩
            (singleQ p q hpq u ⟨(i.val, n - i.val), by dsimp; omega⟩) = f ⟨(p, q), hpq⟩ u
        let ip : Fin (n + 1) := ⟨p, by dsimp at hpq; omega⟩
        rw [Finset.sum_eq_single ip]
        · dsimp only [ip]
          have hq : n - p = q := by dsimp at hpq; omega
          subst hq
          rw [hsingleQ_self]
        · intro i _ hi
          rw [hsingleQ_ne hpq ⟨(i.val, n - i.val), by dsimp; omega⟩ u
            (fun heq => hi (Fin.ext heq)), map_zero]
        · intro h; exact absurd (Finset.mem_univ ip) h
      right_inv := fun φ => by
        ext x
        change ∑ i : Fin (n + 1),
          φ (singleQ i.val (n - i.val) (by omega) (x ⟨(i.val, n - i.val), by dsimp; omega⟩)) = φ x
        rw [← map_sum]
        congr 1
        funext ⟨⟨p, q⟩, hpq⟩
        rw [Finset.sum_apply]
        let ip : Fin (n + 1) := ⟨p, by dsimp at hpq; omega⟩
        rw [Finset.sum_eq_single ip]
        · dsimp only [ip]
          have hq : n - p = q := by dsimp at hpq; omega
          subst hq
          rw [hsingleQ_self]
        · intro i _ hi
          rw [hsingleQ_ne (by omega) ⟨(p, q), hpq⟩ _ (fun heq => hi (Fin.ext heq.symm))]
        · intro h; exact absurd (Finset.mem_univ ip) h
      map_add' := fun f g => by
        apply LinearMap.ext; intro x
        change (∑ i : Fin (n + 1),
            (f ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩ +
              g ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)
              (x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)) =
          (∑ i : Fin (n + 1),
            f ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩
              (x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)) +
          (∑ i : Fin (n + 1),
            g ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩
              (x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩))
        exact Finset.sum_add_distrib
      map_smul' := fun r f => by
        apply LinearMap.ext; intro x
        change (∑ i : Fin (n + 1),
            (r • f ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)
              (x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)) =
          r • ∑ i : Fin (n + 1),
            f ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩
              (x ⟨(i.val, n - i.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩)
        exact (Finset.smul_sum ..).symm }
  -- eHom intertwines dTotK and dHomTot
  have heHom_comm : ∀ n (f : TotK n), eHom (n + 1) (dTotK n f) = dHomTot n (eHom n f) := by
    intro n f; ext x
    change ∑ i : Fin (n + 2), dTotK n f ⟨(i.val, n + 1 - i.val), by dsimp; omega⟩
        (x ⟨(i.val, n + 1 - i.val), by dsimp; omega⟩) =
      ∑ j : Fin (n + 1),
        f ⟨(j.val, n - j.val), by dsimp; omega⟩
          (dh j.val (n - j.val) (x ⟨(j.val + 1, n - j.val), by dsimp; omega⟩) +
            (-1 : R) ^ j.val • dv j.val (n - j.val) (x ⟨(j.val, n - j.val + 1), by dsimp; omega⟩))
    let hpart (p q : ℕ) (hpq : p + q = n + 1) (u : Q p q) : A :=
      match p, q, hpq, u with
      | 0, _, _, _ => 0
      | p' + 1, q, hpq', u' => dhK p' q (f ⟨(p', q), by dsimp at hpq' ⊢; omega⟩) u'
    let vpart (p q : ℕ) (hpq : p + q = n + 1) (u : Q p q) : A :=
      match p, q, hpq, u with
      | _, 0, _, _ => 0
      | p, q' + 1, hpq', u' => (-1 : R) ^ p • dvK p q' (f ⟨(p, q'), by dsimp at hpq' ⊢; omega⟩) u'
    have hsplit : ∀ (p q : ℕ) (hpq : p + q = n + 1) (u : Q p q),
        dTotK n f ⟨(p, q), hpq⟩ u = hpart p q hpq u + vpart p q hpq u := by
      intro p q hpq u; cases p <;> cases q <;> simp [dTotK, hpart, vpart]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsum_h :
        (∑ i : Fin (n + 2), hpart i.val (n + 1 - i.val) (by omega)
          (x ⟨(i.val, n + 1 - i.val), by dsimp; omega⟩)) =
        ∑ j : Fin (n + 1),
          f ⟨(j.val, n - j.val), by dsimp; omega⟩
            (dh j.val (n - j.val) (x ⟨(j.val + 1, n - j.val), by dsimp; omega⟩)) := by
      rw [Fin.sum_univ_succ]
      rw [show hpart (0 : Fin (n + 2)).val (n + 1 - (0 : Fin (n + 2)).val) (by omega) _ = 0 from rfl,
        zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : n + 1 - (j.val + 1) = n - j.val := by omega
      have hheq : ∀ (q1 q2 : ℕ), q1 = q2 →
          ∀ (h1 : j.val + q1 = n) (h2 : j.val + q2 = n)
            (h3 : (j.val + 1) + q1 = n + 1) (h4 : (j.val + 1) + q2 = n + 1),
          dhK j.val q1 (f ⟨(j.val, q1), h1⟩) (x ⟨(j.val + 1, q1), h3⟩) =
            f ⟨(j.val, q2), h2⟩ (dh j.val q2 (x ⟨(j.val + 1, q2), h4⟩)) := by
        rintro q1 _ rfl _ _ _ _; rfl
      exact hheq (n + 1 - (j.val + 1)) (n - j.val) hsub (by omega) (by omega) (by omega) (by omega)
    have hsum_v :
        (∑ i : Fin (n + 2), vpart i.val (n + 1 - i.val) (by omega)
          (x ⟨(i.val, n + 1 - i.val), by dsimp; omega⟩)) =
        ∑ j : Fin (n + 1),
          f ⟨(j.val, n - j.val), by dsimp; omega⟩
            ((-1 : R) ^ j.val • dv j.val (n - j.val) (x ⟨(j.val, n - j.val + 1), by dsimp; omega⟩)) := by
      rw [Fin.sum_univ_castSucc]
      rw [show vpart (Fin.last (n + 1)).val (n + 1 - (Fin.last (n + 1)).val) (by omega) _ = 0 by
        have hl : n + 1 - (Fin.last (n + 1)).val = 0 := by simp
        have hz : ∀ (q0 : ℕ), q0 = 0 → ∀ (h0 : (Fin.last (n + 1)).val + q0 = n + 1)
            (u : Q (Fin.last (n + 1)).val q0), vpart (Fin.last (n + 1)).val q0 h0 u = 0 := by
          rintro _ rfl _ _; rfl
        exact hz _ hl _ _, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : n + 1 - j.val = (n - j.val) + 1 := by omega
      have hveq : ∀ (q1 q2 : ℕ), q1 = q2 + 1 →
          ∀ (h1 : j.val + q1 = n + 1) (h2 : j.val + q2 = n) (h3 : j.val + (q2 + 1) = n + 1),
          vpart j.val q1 h1 (x ⟨(j.val, q1), h1⟩) =
            f ⟨(j.val, q2), h2⟩ ((-1 : R) ^ j.val • dv j.val q2 (x ⟨(j.val, q2 + 1), h3⟩)) := by
        rintro _ q2 rfl _ _ _
        change (-1 : R) ^ j.val • f ⟨(j.val, q2), _⟩ (dv j.val q2 (x ⟨(j.val, q2 + 1), _⟩)) = _
        rw [map_smul]
      exact hveq (n + 1 - j.val) (n - j.val) hsub (by omega) (by omega) (by omega)
    rw [hsum_h, hsum_v, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (map_add _ _ _).symm
  -- (5) dTotK^2 = 0
  have hdTotK2 : ∀ n, (dTotK (n + 1)).comp (dTotK n) = 0 := by
    intro n; apply LinearMap.ext; intro f
    apply (eHom (n + 2)).injective
    rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, heHom_comm, heHom_comm]
    apply LinearMap.ext; intro x
    have h := LinearMap.congr_fun (hdTotQ2 n) x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
    change eHom n f (dTotQ n (dTotQ (n + 1) x)) = 0
    rw [h, map_zero]
  -- (7) H^0(TotK) ≃ₗ[R] H^0(Hom(TotQ, A))
  have hHTot0_equiv : Nonempty (HTot0 ≃ₗ[R] HExtTot0) := by
    refine ⟨LinearEquiv.ofLinearMap
      { toFun := fun z => ⟨eHom 0 z.1, by
          change dHomTot 0 (eHom 0 z.1) = 0
          rw [← heHom_comm 0 z.1, z.2, map_zero]⟩
        map_add' := fun z1 z2 => Subtype.ext (map_add (eHom 0) z1.1 z2.1)
        map_smul' := fun r z => Subtype.ext (map_smul (eHom 0) r z.1) }
      { toFun := fun w => ⟨(eHom 0).symm w.1, by
          change dTotK 0 ((eHom 0).symm w.1) = 0
          apply (eHom 1).injective
          rw [map_zero, heHom_comm, LinearEquiv.apply_symm_apply]
          exact w.2⟩
        map_add' := fun w1 w2 => Subtype.ext (map_add (eHom 0).symm w1.1 w2.1)
        map_smul' := fun r w => Subtype.ext (map_smul (eHom 0).symm r w.1) }
      (by apply LinearMap.ext; intro w; exact Subtype.ext ((eHom 0).apply_symm_apply w.1))
      (by apply LinearMap.ext; intro z; exact Subtype.ext ((eHom 0).symm_apply_apply z.1))⟩
  -- (8) H^{n+1}(TotK) ≃ₗ[R] H^{n+1}(Hom(TotQ, A))
  have hHTotS_equiv : ∀ n, Nonempty (HTotS n ≃ₗ[R] HExtTotS n) := by
    intro n
    let kerMap : LinearMap.ker (dTotK (n + 1)) →ₗ[R] LinearMap.ker (dHomTot (n + 1)) :=
      { toFun := fun z => ⟨eHom (n + 1) z.1, by
          change dHomTot (n + 1) (eHom (n + 1) z.1) = 0
          rw [← heHom_comm (n + 1) z.1, z.2, map_zero]⟩
        map_add' := fun z1 z2 => Subtype.ext (map_add (eHom (n + 1)) z1.1 z2.1)
        map_smul' := fun r z => Subtype.ext (map_smul (eHom (n + 1)) r z.1) }
    let kerInv : LinearMap.ker (dHomTot (n + 1)) →ₗ[R] LinearMap.ker (dTotK (n + 1)) :=
      { toFun := fun w => ⟨(eHom (n + 1)).symm w.1, by
          change dTotK (n + 1) ((eHom (n + 1)).symm w.1) = 0
          apply (eHom (n + 2)).injective
          rw [map_zero, heHom_comm, LinearEquiv.apply_symm_apply]
          exact w.2⟩
        map_add' := fun w1 w2 => Subtype.ext (map_add (eHom (n + 1)).symm w1.1 w2.1)
        map_smul' := fun r w => Subtype.ext (map_smul (eHom (n + 1)).symm r w.1) }
    let fwd : HTotS n →ₗ[R] HExtTotS n :=
      Submodule.liftQ _ ((Submodule.mkQ _).comp kerMap) (by
        intro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        change eHom (n + 1) z.1 ∈ LinearMap.range (dHomTot n)
        obtain ⟨u, hu⟩ := hz
        refine ⟨eHom n u, ?_⟩
        change dHomTot n (eHom n u) = eHom (n + 1) z.1
        rw [← heHom_comm n u, hu]; rfl)
    let bwd : HExtTotS n →ₗ[R] HTotS n :=
      Submodule.liftQ _ ((Submodule.mkQ _).comp kerInv) (by
        intro w hw
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        change (eHom (n + 1)).symm w.1 ∈ LinearMap.range (dTotK n)
        obtain ⟨v, hv⟩ := hw
        refine ⟨(eHom n).symm v, ?_⟩
        apply (eHom (n + 1)).injective
        rw [heHom_comm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact hv)
    refine ⟨LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun c => Quotient.inductionOn c fun w =>
        congrArg Submodule.Quotient.mk (Subtype.ext ((eHom (n + 1)).apply_symm_apply w.1)))
      (LinearMap.ext fun c => Quotient.inductionOn c fun z =>
        congrArg Submodule.Quotient.mk (Subtype.ext ((eHom (n + 1)).symm_apply_apply z.1)))⟩
  -- (9)-(12) Stupid filtration properties
  have hfilt_anti : ∀ r n, filt (r + 1) n ≤ filt r n :=
    fun r n _ hf s hp => hf s (Nat.lt_succ_of_lt hp)
  have hfilt_zero : ∀ n, filt 0 n = ⊤ :=
    fun _ => eq_top_iff.mpr fun _ _ _ hp => absurd hp (Nat.not_lt_zero _)
  have hfilt_top : ∀ n, filt (n + 1) n = ⊥ :=
    fun n => eq_bot_iff.mpr fun f hf => by
      funext s; exact hf s (by have := s.2; omega)
  have hfilt_diff : ∀ r n, (dTotK n) '' (filt r n : Set (TotK n)) ⊆
      (filt r (n + 1) : Set (TotK (n + 1))) := by
    rintro r n _ ⟨f, hf, rfl⟩ ⟨⟨p, q⟩, hpq⟩ hp
    dsimp only at hp
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q' =>
        dsimp only [dTotK, LinearMap.coe_mk, AddHom.coe_mk]
        have hq0 : 0 + q' = n := by omega
        have hfq : f ⟨(0, q'), hq0⟩ = 0 := hf ⟨(0, q'), hq0⟩ hp
        rw [hfq, map_zero, smul_zero]
    | succ p' =>
      cases q with
      | zero =>
        dsimp only [dTotK, LinearMap.coe_mk, AddHom.coe_mk]
        have hp0 : p' + 0 = n := by omega
        have hfp : f ⟨(p', 0), hp0⟩ = 0 := hf ⟨(p', 0), hp0⟩ (Nat.lt_of_succ_lt hp)
        rw [hfp, map_zero]
      | succ q' =>
        dsimp only [dTotK, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : p' + (q' + 1) = n := by omega
        have h2 : (p' + 1) + q' = n := by omega
        have hf1 : f ⟨(p', q' + 1), h1⟩ = 0 := hf ⟨(p', q' + 1), h1⟩ (Nat.lt_of_succ_lt hp)
        have hf2 : f ⟨(p' + 1, q'), h2⟩ = 0 := hf ⟨(p' + 1, q'), h2⟩ hp
        rw [hf1, hf2, map_zero, map_zero, smul_zero, add_zero]
  -- (13) Associated graded gr^p TotK^{p+q} ≃ₗ[R] K p q
  have hgr : ∀ p q, ∃ egr : ((filt p (p + q)) ⧸
      Submodule.comap (filt p (p + q)).subtype (filt (p + 1) (p + q))) ≃ₗ[R] K p q,
      ∀ f : filt p (p + q), egr (Submodule.Quotient.mk f) = f.1 ⟨(p, q), rfl⟩ := by
    intro p q
    let ev : filt p (p + q) →ₗ[R] K p q :=
      { toFun := fun f => f.1 ⟨(p, q), rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let egr_fwd := Submodule.liftQ
      (Submodule.comap (filt p (p + q)).subtype (filt (p + 1) (p + q))) ev
      (fun f hf => hf ⟨(p, q), rfl⟩ (Nat.lt_succ_self p))
    let incl : K p q →ₗ[R] filt p (p + q) :=
      { toFun := fun g => ⟨singleK p q rfl g, fun s hs => hsingleK_ne rfl s g (by omega)⟩
        map_add' := fun g1 g2 => Subtype.ext (hsingleK_add rfl g1 g2)
        map_smul' := fun r g => Subtype.ext (hsingleK_smul rfl r g) }
    let egr_bwd : K p q →ₗ[R] ((filt p (p + q)) ⧸
        Submodule.comap (filt p (p + q)).subtype (filt (p + 1) (p + q))) :=
      (Submodule.mkQ _).comp incl
    refine ⟨LinearEquiv.ofLinearMap egr_fwd egr_bwd
      (LinearMap.ext fun g => by
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        change ev (incl g) = g
        exact hsingleK_self rfl g)
      (LinearMap.ext fun c => Quotient.inductionOn c fun f => by
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        change Submodule.Quotient.mk (incl (f.1 ⟨(p, q), rfl⟩)) = Submodule.Quotient.mk f
        rw [Submodule.Quotient.eq]
        rintro ⟨⟨p', q'⟩, hpq'⟩ hp'
        by_cases h : p' = p
        · have hq : q' = q := by dsimp at hpq'; omega
          subst p'; subst q'
          change singleK p q rfl (f.1 ⟨(p, q), rfl⟩) ⟨(p, q), rfl⟩ - f.1 ⟨(p, q), rfl⟩ = 0
          rw [hsingleK_self, sub_self]
        · change singleK p q rfl (f.1 ⟨(p, q), rfl⟩) ⟨(p', q'), hpq'⟩ - f.1 ⟨(p', q'), hpq'⟩ = 0
          rw [hsingleK_ne rfl ⟨(p', q'), hpq'⟩ _ h, f.2 ⟨(p', q'), hpq'⟩ (by dsimp at hp' ⊢; omega),
            sub_self]),
      fun _ => rfl⟩
  -- (14) d1 differential on E1 page
  have hd1 : ∃ (d1_0 : ∀ p, Hcol0 p →ₗ[R] Hcol0 (p + 1))
      (d1_S : ∀ p q, HcolS p q →ₗ[R] HcolS (p + 1) q),
      (∀ p, (d1_0 (p + 1)).comp (d1_0 p) = 0) ∧
      (∀ p q, (d1_S (p + 1) q).comp (d1_S p q) = 0) ∧
      (∀ p (f : Hcol0 p), (d1_0 p f).1 = dhK p 0 f.1) ∧
      (∀ p q (f : LinearMap.ker (dvK p (q + 1)))
        (hf : dhK p (q + 1) f.1 ∈ LinearMap.ker (dvK (p + 1) (q + 1))),
        d1_S p q (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨dhK p (q + 1) f.1, hf⟩) := by
    let d1_0 (p : ℕ) : Hcol0 p →ₗ[R] Hcol0 (p + 1) :=
      { toFun := fun f => ⟨dhK p 0 f.1, by
          change dvK (p + 1) 0 (dhK p 0 f.1) = 0
          have hc := LinearMap.congr_fun (hcommK p 0) f.1
          simp only [LinearMap.comp_apply] at hc
          rw [hc, f.2, map_zero]⟩
        map_add' := fun f1 f2 => Subtype.ext (map_add (dhK p 0) f1.1 f2.1)
        map_smul' := fun r f => Subtype.ext (map_smul (dhK p 0) r f.1) }
    let d1_S (p q : ℕ) : HcolS p q →ₗ[R] HcolS (p + 1) q :=
      Submodule.liftQ _
        ((Submodule.mkQ _).comp
          ({ toFun := fun f => ⟨dhK p (q + 1) f.1, by
              change dvK (p + 1) (q + 1) (dhK p (q + 1) f.1) = 0
              have hc := LinearMap.congr_fun (hcommK p (q + 1)) f.1
              simp only [LinearMap.comp_apply] at hc
              rw [hc, f.2, map_zero]⟩
             map_add' := fun f1 f2 => Subtype.ext (map_add (dhK p (q + 1)) f1.1 f2.1)
             map_smul' := fun r f => Subtype.ext (map_smul (dhK p (q + 1)) r f.1) } :
            LinearMap.ker (dvK p (q + 1)) →ₗ[R] LinearMap.ker (dvK (p + 1) (q + 1))))
        (by
          intro f hf
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          obtain ⟨g, hg⟩ := hf
          refine ⟨dhK p q g, ?_⟩
          have hc := LinearMap.congr_fun (hcommK p q) g
          simp only [LinearMap.comp_apply] at hc
          rw [hc, hg]; rfl)
    refine ⟨d1_0, d1_S, ?_, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro p; apply LinearMap.ext; intro f
      exact Subtype.ext (LinearMap.congr_fun (hdhK2 p 0) f.1)
    · intro p q
      apply LinearMap.ext; intro c; refine Quotient.inductionOn c fun f => ?_
      change Submodule.Quotient.mk
        (⟨dhK (p + 1) (q + 1) (dhK p (q + 1) f.1), by
          change dvK (p + 2) (q + 1) (dhK (p + 1) (q + 1) (dhK p (q + 1) f.1)) = 0
          have h0 : dhK (p + 1) (q + 1) (dhK p (q + 1) f.1) = 0 :=
            LinearMap.congr_fun (hdhK2 p (q + 1)) f.1
          rw [h0, map_zero]⟩ :
          LinearMap.ker (dvK (p + 2) (q + 1))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨0, by rw [map_zero]; exact (LinearMap.congr_fun (hdhK2 p (q + 1)) f.1).symm⟩
  -- (15) Degeneration when every P_p is projective (Q_{p,q+1} = 0)
  have hproj_deg : (∀ p q, Subsingleton (Q p (q + 1))) →
      (∀ p q, Subsingleton (HcolS p q)) ∧
      (∃ e0 : HTot0 ≃ₗ[R] LinearMap.ker (dhK 0 0), ∀ z : HTot0, (e0 z).1 = z.1 ⟨(0, 0), rfl⟩) ∧
      (∀ n, Nonempty (HTotS n ≃ₗ[R] coh (dhK n 0) (dhK (n + 1) 0))) := by
    intro hsub
    have hKsub : ∀ p q, Subsingleton (K p (q + 1)) := fun p q =>
      ⟨fun f g => by
        have := hsub p q
        ext x; exact (congrArg f (Subsingleton.elim x 0)).trans
          ((map_zero f).trans ((map_zero g).symm.trans (congrArg g (Subsingleton.elim 0 x))))⟩
    have hHcol_sub : ∀ p q, Subsingleton (HcolS p q) := fun p q => by
      have := hKsub p q
      refine ⟨fun a b => Quotient.inductionOn₂ a b fun fa fb => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim fa.1 fb.1))
    have hTotK_eq : ∀ n (f : TotK n) (s : Idx n), 1 ≤ s.1.2 → f s = 0 := by
      rintro n f ⟨⟨p, q⟩, hpq⟩ hq
      cases q with
      | zero => dsimp at hq; omega
      | succ q' => have := hKsub p q'; exact Subsingleton.elim _ _
    have hdTotK_zero : ∀ n (f : TotK n),
        dTotK n f ⟨(n + 1, 0), rfl⟩ = dhK n 0 (f ⟨(n, 0), rfl⟩) := fun _ _ => rfl
    have hdTotK_other : ∀ n (f : TotK n) (s : Idx (n + 1)),
        s.1.1 ≠ n + 1 → dTotK n f s = 0 := by
      intro n f s hne
      exact hTotK_eq (n + 1) (dTotK n f) s (by have := s.2; omega)
    let e0 : HTot0 ≃ₗ[R] LinearMap.ker (dhK 0 0) :=
      LinearEquiv.ofLinearMap
        { toFun := fun z => ⟨z.1 ⟨(0, 0), rfl⟩, by
            have h := congrFun z.2 ⟨(1, 0), rfl⟩
            rwa [hdTotK_zero 0 z.1] at h⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        { toFun := fun g => ⟨singleK 0 0 rfl g.1, by
            funext s
            by_cases hp : s.1.1 = 1
            · rcases s with ⟨⟨p, q⟩, hpq⟩
              have hp1 : p = 1 := hp
              have hq0 : q = 0 := by dsimp at hpq; omega
              subst hp1; subst hq0
              rw [hdTotK_zero 0, hsingleK_self]; exact g.2
            · exact hdTotK_other 0 _ s hp⟩
          map_add' := fun g1 g2 => Subtype.ext (hsingleK_add rfl g1.1 g2.1)
          map_smul' := fun r g => Subtype.ext (hsingleK_smul rfl r g.1) }
        (LinearMap.ext fun g => Subtype.ext (hsingleK_self rfl g.1))
        (LinearMap.ext fun z => Subtype.ext <| funext fun ⟨⟨p, q⟩, hpq⟩ => by
          have hp0 : p = 0 := by dsimp at hpq; omega
          have hq0 : q = 0 := by dsimp at hpq; omega
          subst hp0; subst hq0; exact hsingleK_self rfl (z.1 ⟨(0, 0), rfl⟩))
    refine ⟨hHcol_sub, ⟨e0, fun _ => rfl⟩, fun n => ?_⟩
    let kfwd : LinearMap.ker (dTotK (n + 1)) →ₗ[R] LinearMap.ker (dhK (n + 1) 0) :=
      { toFun := fun z => ⟨z.1 ⟨(n + 1, 0), rfl⟩, by
          have h := congrFun z.2 ⟨(n + 2, 0), rfl⟩
          rwa [hdTotK_zero (n + 1) z.1] at h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let kbwd : LinearMap.ker (dhK (n + 1) 0) →ₗ[R] LinearMap.ker (dTotK (n + 1)) :=
      { toFun := fun g => ⟨singleK (n + 1) 0 rfl g.1, by
          funext s
          by_cases hp : s.1.1 = n + 2
          · rcases s with ⟨⟨p, q⟩, hpq⟩
            have hp' : p = n + 2 := hp
            have hq' : q = 0 := by dsimp at hpq; omega
            subst hp'; subst hq'
            rw [hdTotK_zero (n + 1), hsingleK_self]; exact g.2
          · exact hdTotK_other (n + 1) _ s hp⟩
        map_add' := fun g1 g2 => Subtype.ext (hsingleK_add rfl g1.1 g2.1)
        map_smul' := fun r g => Subtype.ext (hsingleK_smul rfl r g.1) }
    let fwd : HTotS n →ₗ[R] coh (dhK n 0) (dhK (n + 1) 0) :=
      Submodule.liftQ _ ((Submodule.mkQ _).comp kfwd) (by
        intro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        obtain ⟨u, hu⟩ := hz
        refine ⟨u ⟨(n, 0), rfl⟩, ?_⟩
        have h := congrFun hu ⟨(n + 1, 0), rfl⟩
        rwa [hdTotK_zero n u] at h)
    let bwd : coh (dhK n 0) (dhK (n + 1) 0) →ₗ[R] HTotS n :=
      Submodule.liftQ _ ((Submodule.mkQ _).comp kbwd) (by
        intro g hg
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        obtain ⟨v, hv⟩ := hg
        refine ⟨singleK n 0 rfl v, ?_⟩
        funext s
        by_cases hp : s.1.1 = n + 1
        · rcases s with ⟨⟨p, q⟩, hpq⟩
          have hp' : p = n + 1 := hp
          have hq' : q = 0 := by dsimp at hpq; omega
          subst hp'; subst hq'
          rw [hdTotK_zero n, hsingleK_self (n := n) (p0 := n) (q0 := 0) rfl v]
          change dhK n 0 v = singleK (n + 1) 0 rfl g.1 ⟨(n + 1, 0), rfl⟩
          rw [hsingleK_self (n := n + 1) (p0 := n + 1) (q0 := 0) rfl g.1]
          exact hv
        · rw [hdTotK_other n _ s hp]
          change 0 = singleK (n + 1) 0 rfl g.1 s
          rw [hsingleK_ne (n := n + 1) (p0 := n + 1) (q0 := 0) rfl s g.1 hp])
    refine ⟨LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun c => Quotient.inductionOn c fun g =>
        congrArg Submodule.Quotient.mk (Subtype.ext (hsingleK_self rfl g.1)))
      (LinearMap.ext fun c => Quotient.inductionOn c fun z =>
        congrArg Submodule.Quotient.mk (Subtype.ext <| funext fun s => by
          by_cases hp : s.1.1 = n + 1
          · rcases s with ⟨⟨p, q⟩, hpq⟩
            have hp' : p = n + 1 := hp
            have hq' : q = 0 := by dsimp at hpq; omega
            subst hp'; subst hq'
            exact hsingleK_self (n := n + 1) (p0 := n + 1) (q0 := 0) rfl (z.1 ⟨(n + 1, 0), rfl⟩)
          · change singleK (n + 1) 0 rfl (z.1 ⟨(n + 1, 0), rfl⟩) s = z.1 s
            rw [hsingleK_ne (n := n + 1) (p0 := n + 1) (q0 := 0) rfl s _ hp]
            exact (hTotK_eq (n + 1) z.1 s (by have := s.2; omega)).symm))⟩
  -- (16) Two-term resolution long exact sequence (Q_{p,q} = 0 for p ≥ 2)
  have htwo_term : (∀ p q, 2 ≤ p → Subsingleton (Q p q)) →
      ∃ (r0 : HTot0 →ₗ[R] Hcol0 0) (d0 : Hcol0 0 →ₗ[R] Hcol0 1)
        (δ0 : Hcol0 1 →ₗ[R] HTotS 0) (rS : ∀ q, HTotS q →ₗ[R] HcolS 0 q)
        (dq : ∀ q, HcolS 0 q →ₗ[R] HcolS 1 q) (δS : ∀ q, HcolS 1 q →ₗ[R] HTotS (q + 1)),
        Function.Injective r0 ∧ LinearMap.range r0 = LinearMap.ker d0 ∧
        LinearMap.range d0 = LinearMap.ker δ0 ∧ LinearMap.range δ0 = LinearMap.ker (rS 0) ∧
        (∀ q, LinearMap.range (rS q) = LinearMap.ker (dq q)) ∧
        (∀ q, LinearMap.range (dq q) = LinearMap.ker (δS q)) ∧
        (∀ q, LinearMap.range (δS q) = LinearMap.ker (rS (q + 1))) := by
    intro hsub
    have hKsub : ∀ p q, 2 ≤ p → Subsingleton (K p q) := fun p q hp =>
      ⟨fun f g => by
        have := hsub p q hp
        ext x; exact (congrArg f (Subsingleton.elim x 0)).trans
          ((map_zero f).trans ((map_zero g).symm.trans (congrArg g (Subsingleton.elim 0 x))))⟩
    have hdTotK_0 : ∀ n (f : TotK n),
        dTotK n f ⟨(0, n + 1), by dsimp; omega⟩ = dvK 0 n (f ⟨(0, n), by dsimp; omega⟩) := by
      intro n f
      change (-1 : R) ^ 0 • dvK 0 n (f ⟨(0, n), by dsimp; omega⟩) = _
      rw [pow_zero, one_smul]
    have hdTotK_10 : ∀ (f : TotK 0), dTotK 0 f ⟨(1, 0), rfl⟩ = dhK 0 0 (f ⟨(0, 0), rfl⟩) :=
      fun _ => rfl
    have hdTotK_1S : ∀ n (f : TotK (n + 1)),
        dTotK (n + 1) f ⟨(1, n + 1), by dsimp; omega⟩ =
          dhK 0 (n + 1) (f ⟨(0, n + 1), by dsimp; omega⟩) -
            dvK 1 n (f ⟨(1, n), by dsimp; omega⟩) := by
      intro n f
      change dhK 0 (n + 1) (f ⟨(0, n + 1), by dsimp; omega⟩) +
          (-1 : R) ^ 1 • dvK 1 n (f ⟨(1, n), by dsimp; omega⟩) = _
      rw [pow_one, neg_one_smul, sub_eq_add_neg]
    have hsingleK1_ker : ∀ q (g : K 1 q), dvK 1 q g = 0 →
        dTotK (q + 1) (singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g) = 0 := by
      intro q g hg
      funext ⟨⟨p, r⟩, hpr⟩
      match p with
      | 0 =>
        have hr : r = q + 2 := by dsimp at hpr; omega
        subst hr
        have hne : singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g ⟨(0, q + 1), by dsimp; omega⟩ = 0 :=
          hsingleK_ne (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q)
            ⟨(0, q + 1), by dsimp; omega⟩ g (by dsimp; decide)
        rw [hdTotK_0 (q + 1), hne, map_zero]; rfl
      | 1 =>
        have hr : r = q + 1 := by dsimp at hpr; omega
        subst hr
        have hne : singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g ⟨(0, q + 1), by dsimp; omega⟩ = 0 :=
          hsingleK_ne (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q)
            ⟨(0, q + 1), by dsimp; omega⟩ g (by dsimp; decide)
        have hsf : singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g ⟨(1, q), Nat.add_comm 1 q⟩ = g :=
          hsingleK_self (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q) g
        rw [hdTotK_1S q, hne, hsf, map_zero, zero_sub, hg, neg_zero]; rfl
      | p' + 2 =>
        have := hKsub (p' + 2) r (by omega)
        exact Subsingleton.elim _ _
    let r0 : HTot0 →ₗ[R] Hcol0 0 :=
      { toFun := fun z => ⟨z.1 ⟨(0, 0), rfl⟩, by
          have h := congrFun z.2 ⟨(0, 1), rfl⟩
          rwa [hdTotK_0 0 z.1] at h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let d0 : Hcol0 0 →ₗ[R] Hcol0 1 :=
      { toFun := fun f => ⟨dhK 0 0 f.1, by
          change dvK 1 0 (dhK 0 0 f.1) = 0
          have hc := LinearMap.congr_fun (hcommK 0 0) f.1
          simp only [LinearMap.comp_apply] at hc
          rw [hc, f.2, map_zero]⟩
        map_add' := fun f1 f2 => Subtype.ext (map_add (dhK 0 0) f1.1 f2.1)
        map_smul' := fun r f => Subtype.ext (map_smul (dhK 0 0) r f.1) }
    let δ0 : Hcol0 1 →ₗ[R] HTotS 0 :=
      (Submodule.mkQ _).comp
        ({ toFun := fun g => ⟨singleK 1 0 rfl g.1, hsingleK1_ker 0 g.1 g.2⟩
           map_add' := fun g1 g2 => Subtype.ext (hsingleK_add rfl g1.1 g2.1)
           map_smul' := fun r g => Subtype.ext (hsingleK_smul rfl r g.1) } :
          Hcol0 1 →ₗ[R] LinearMap.ker (dTotK 1))
    let rS (q : ℕ) : HTotS q →ₗ[R] HcolS 0 q :=
      Submodule.liftQ _
        ((Submodule.mkQ _).comp
          ({ toFun := fun z => ⟨z.1 ⟨(0, q + 1), by dsimp; omega⟩, by
              have h := congrFun z.2 ⟨(0, q + 2), by dsimp; omega⟩
              rwa [hdTotK_0 (q + 1) z.1] at h⟩
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl } :
            LinearMap.ker (dTotK (q + 1)) →ₗ[R] LinearMap.ker (dvK 0 (q + 1))))
        (by
          intro z hz
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          obtain ⟨u, hu⟩ := hz
          refine ⟨u ⟨(0, q), by dsimp; omega⟩, ?_⟩
          have h := congrFun hu ⟨(0, q + 1), by dsimp; omega⟩
          rwa [hdTotK_0 q u] at h)
    let dq (q : ℕ) : HcolS 0 q →ₗ[R] HcolS 1 q :=
      Submodule.liftQ _
        ((Submodule.mkQ _).comp
          ({ toFun := fun f => ⟨dhK 0 (q + 1) f.1, by
              change dvK 1 (q + 1) (dhK 0 (q + 1) f.1) = 0
              have hc := LinearMap.congr_fun (hcommK 0 (q + 1)) f.1
              simp only [LinearMap.comp_apply] at hc
              rw [hc, f.2, map_zero]⟩
             map_add' := fun f1 f2 => Subtype.ext (map_add (dhK 0 (q + 1)) f1.1 f2.1)
             map_smul' := fun r f => Subtype.ext (map_smul (dhK 0 (q + 1)) r f.1) } :
            LinearMap.ker (dvK 0 (q + 1)) →ₗ[R] LinearMap.ker (dvK 1 (q + 1))))
        (by
          intro f hf
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          obtain ⟨g, hg⟩ := hf
          refine ⟨dhK 0 q g, ?_⟩
          have hc := LinearMap.congr_fun (hcommK 0 q) g
          simp only [LinearMap.comp_apply] at hc
          rw [hc, hg]; rfl)
    let δS (q : ℕ) : HcolS 1 q →ₗ[R] HTotS (q + 1) :=
      Submodule.liftQ _
        ((Submodule.mkQ _).comp
          ({ toFun := fun g => ⟨singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1,
              hsingleK1_ker (q + 1) g.1 g.2⟩
             map_add' := fun g1 g2 => Subtype.ext (hsingleK_add (Nat.add_comm 1 (q + 1)) g1.1 g2.1)
             map_smul' := fun r g => Subtype.ext (hsingleK_smul (Nat.add_comm 1 (q + 1)) r g.1) } :
            LinearMap.ker (dvK 1 (q + 1)) →ₗ[R] LinearMap.ker (dTotK (q + 2))))
        (by
          intro g hg
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          obtain ⟨h, hh⟩ := hg
          refine ⟨singleK (n := q + 1) 1 q (Nat.add_comm 1 q) (-h), ?_⟩
          funext ⟨⟨p, r⟩, hpr⟩
          match p with
          | 0 =>
            have hr : r = q + 2 := by dsimp at hpr; omega
            subst hr
            have hne1 : singleK (n := q + 1) 1 q (Nat.add_comm 1 q) (-h)
                ⟨(0, q + 1), by dsimp; omega⟩ = 0 :=
              hsingleK_ne (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q)
                ⟨(0, q + 1), by dsimp; omega⟩ (-h) (by dsimp; decide)
            have hne2 : singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1
                ⟨(0, q + 2), by dsimp; omega⟩ = 0 :=
              hsingleK_ne (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1))
                ⟨(0, q + 2), by dsimp; omega⟩ g.1 (by dsimp; decide)
            change dTotK (q + 1) (singleK (n := q + 1) 1 q (Nat.add_comm 1 q) (-h))
                ⟨(0, q + 2), by dsimp; omega⟩ =
              singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1
                ⟨(0, q + 2), by dsimp; omega⟩
            rw [hdTotK_0 (q + 1), hne1, hne2, map_zero]
          | 1 =>
            have hr : r = q + 1 := by dsimp at hpr; omega
            subst hr
            have hne1 : singleK (n := q + 1) 1 q (Nat.add_comm 1 q) (-h)
                ⟨(0, q + 1), by dsimp; omega⟩ = 0 :=
              hsingleK_ne (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q)
                ⟨(0, q + 1), by dsimp; omega⟩ (-h) (by dsimp; decide)
            have hsf1 : singleK (n := q + 1) 1 q (Nat.add_comm 1 q) (-h)
                ⟨(1, q), Nat.add_comm 1 q⟩ = -h :=
              hsingleK_self (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q) (-h)
            have hsf2 : singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1
                ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩ = g.1 :=
              hsingleK_self (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1)) g.1
            change dTotK (q + 1) (singleK (n := q + 1) 1 q (Nat.add_comm 1 q) (-h))
                ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩ =
              singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1
                ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩
            rw [hdTotK_1S q, hne1, hsf1, hsf2, map_zero, zero_sub, map_neg, neg_neg, hh]
            rfl
          | p' + 2 =>
            have := hKsub (p' + 2) r (by omega)
            exact Subsingleton.elim _ _)
    refine ⟨r0, d0, δ0, rS, dq, δS, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z1 z2 h
      apply Subtype.ext; funext ⟨⟨p, q⟩, hpq⟩
      have hp0 : p = 0 := by dsimp at hpq; omega
      have hq0 : q = 0 := by dsimp at hpq; omega
      subst hp0; subst hq0
      exact congrArg Subtype.val h
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        apply Subtype.ext
        have h := congrFun z.2 ⟨(1, 0), rfl⟩
        rwa [hdTotK_10 z.1] at h
      · intro f hf
        refine ⟨⟨singleK 0 0 rfl f.1, ?_⟩, Subtype.ext (hsingleK_self rfl f.1)⟩
        funext ⟨⟨p, q⟩, hpq⟩
        match p with
        | 0 =>
          have hq : q = 1 := by dsimp at hpq; omega
          subst hq
          rw [hdTotK_0 0, hsingleK_self rfl]; exact f.2
        | 1 =>
          have hq : q = 0 := by dsimp at hpq; omega
          subst hq
          rw [hdTotK_10, hsingleK_self rfl]; exact congrArg Subtype.val hf
        | p' + 2 => dsimp at hpq; omega
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨f, rfl⟩
        change Submodule.Quotient.mk (⟨singleK 1 0 rfl (dhK 0 0 f.1),
          hsingleK1_ker 0 (dhK 0 0 f.1) (by
            have hc := LinearMap.congr_fun (hcommK 0 0) f.1
            simp only [LinearMap.comp_apply] at hc
            rw [hc, f.2, map_zero])⟩ : LinearMap.ker (dTotK 1)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨singleK 0 0 rfl f.1, ?_⟩
        funext ⟨⟨p, q⟩, hpq⟩
        match p with
        | 0 =>
          have hq : q = 1 := by dsimp at hpq; omega
          subst hq
          change dTotK 0 (singleK (n := 0) 0 0 rfl f.1) ⟨(0, 1), rfl⟩ =
            singleK (n := 1) 1 0 rfl (dhK 0 0 f.1) ⟨(0, 1), rfl⟩
          rw [hdTotK_0 0, hsingleK_self (n := 0) (p0 := 0) (q0 := 0) rfl f.1,
            hsingleK_ne (n := 1) (p0 := 1) (q0 := 0) rfl ⟨(0, 1), rfl⟩ _ (by dsimp; decide)]
          exact f.2
        | 1 =>
          have hq : q = 0 := by dsimp at hpq; omega
          subst hq
          change dTotK 0 (singleK (n := 0) 0 0 rfl f.1) ⟨(1, 0), rfl⟩ =
            singleK (n := 1) 1 0 rfl (dhK 0 0 f.1) ⟨(1, 0), rfl⟩
          rw [hdTotK_10, hsingleK_self (n := 0) (p0 := 0) (q0 := 0) rfl f.1,
            hsingleK_self (n := 1) (p0 := 1) (q0 := 0) rfl _]
        | p' + 2 => dsimp at hpq; omega
      · intro g hg
        change Submodule.Quotient.mk (⟨singleK 1 0 rfl g.1,
          hsingleK1_ker 0 g.1 g.2⟩ : LinearMap.ker (dTotK 1)) = 0 at hg
        rw [Submodule.Quotient.mk_eq_zero] at hg
        obtain ⟨u, hu⟩ := hg
        have hu0 : dvK 0 0 (u ⟨(0, 0), rfl⟩) = 0 := by
          have h := congrFun hu ⟨(0, 1), rfl⟩
          change dTotK 0 u ⟨(0, 1), rfl⟩ = singleK (n := 1) 1 0 rfl g.1 ⟨(0, 1), rfl⟩ at h
          rw [hdTotK_0 0 u,
            hsingleK_ne (n := 1) (p0 := 1) (q0 := 0) rfl ⟨(0, 1), rfl⟩ g.1 (by dsimp; decide)] at h
          exact h
        have hu1 : dhK 0 0 (u ⟨(0, 0), rfl⟩) = g.1 := by
          have h := congrFun hu ⟨(1, 0), rfl⟩
          change dTotK 0 u ⟨(1, 0), rfl⟩ = singleK (n := 1) 1 0 rfl g.1 ⟨(1, 0), rfl⟩ at h
          rw [hdTotK_10 u, hsingleK_self (n := 1) (p0 := 1) (q0 := 0) rfl g.1] at h
          exact h
        exact ⟨⟨u ⟨(0, 0), rfl⟩, hu0⟩, Subtype.ext hu1⟩
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨g, rfl⟩
        change Submodule.Quotient.mk (⟨singleK 1 0 rfl g.1 ⟨(0, 1), rfl⟩, by
          rw [hsingleK_ne (n := 1) (p0 := 1) (q0 := 0) rfl ⟨(0, 1), rfl⟩ g.1 (by dsimp; decide)]
          exact Submodule.zero_mem _⟩ : LinearMap.ker (dvK 0 1)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨0, by
          change 0 = singleK (n := 1) 1 0 rfl g.1 ⟨(0, 1), rfl⟩
          exact (hsingleK_ne (n := 1) (p0 := 1) (q0 := 0) rfl ⟨(0, 1), rfl⟩ g.1
            (by dsimp; decide)).symm⟩
      · intro c hc
        refine Quotient.inductionOn c (fun z hc => ?_) hc
        change Submodule.Quotient.mk (⟨z.1 ⟨(0, 1), rfl⟩, by
          have h := congrFun z.2 ⟨(0, 2), rfl⟩
          rwa [hdTotK_0 1 z.1] at h⟩ : LinearMap.ker (dvK 0 1)) = 0 at hc
        rw [Submodule.Quotient.mk_eq_zero] at hc
        obtain ⟨f, hf⟩ := hc
        have hf' : dvK 0 0 f = z.1 ⟨(0, 1), rfl⟩ := hf
        let gval : K 1 0 := z.1 ⟨(1, 0), rfl⟩ - dhK 0 0 f
        have hg_ker : dvK 1 0 gval = 0 := by
          change dvK 1 0 (z.1 ⟨(1, 0), rfl⟩ - dhK 0 0 f) = 0
          rw [map_sub]
          have hd := congrFun z.2 ⟨(1, 1), rfl⟩
          rw [hdTotK_1S 0 z.1, ← hf'] at hd
          have hc0 := LinearMap.congr_fun (hcommK 0 0) f
          simp only [LinearMap.comp_apply] at hc0
          rw [← hc0] at hd
          rw [Pi.zero_apply] at hd
          have heq := eq_of_sub_eq_zero hd
          rw [heq, sub_self]
        refine ⟨⟨gval, hg_ker⟩, ?_⟩
        change Submodule.Quotient.mk (⟨singleK 1 0 rfl gval, hsingleK1_ker 0 gval hg_ker⟩ :
          LinearMap.ker (dTotK 1)) = Submodule.Quotient.mk z
        rw [Submodule.Quotient.eq]
        refine ⟨singleK 0 0 rfl (-f), ?_⟩
        funext ⟨⟨p, q⟩, hpq⟩
        match p with
        | 0 =>
          have hq : q = 1 := by dsimp at hpq; omega
          subst hq
          rw [hdTotK_0 0, hsingleK_self (n := 0) (p0 := 0) (q0 := 0) rfl (-f), map_neg]
          change -dvK 0 0 f = singleK 1 0 rfl gval ⟨(0, 1), rfl⟩ - z.1 ⟨(0, 1), rfl⟩
          rw [hsingleK_ne (n := 1) (p0 := 1) (q0 := 0) rfl ⟨(0, 1), rfl⟩ gval (by dsimp; decide),
            zero_sub, hf']
        | 1 =>
          have hq : q = 0 := by dsimp at hpq; omega
          subst hq
          rw [hdTotK_10, hsingleK_self (n := 0) (p0 := 0) (q0 := 0) rfl (-f), map_neg]
          change -dhK 0 0 f = singleK 1 0 rfl gval ⟨(1, 0), rfl⟩ - z.1 ⟨(1, 0), rfl⟩
          rw [hsingleK_self (n := 1) (p0 := 1) (q0 := 0) rfl gval]; dsimp only [gval]; abel
        | p' + 2 => dsimp at hpq; omega
    · intro q
      refine le_antisymm ?_ ?_
      · rintro _ ⟨c, rfl⟩
        refine Quotient.inductionOn c fun z => ?_
        change Submodule.Quotient.mk (⟨dhK 0 (q + 1) (z.1 ⟨(0, q + 1), by dsimp; omega⟩), by
          change dvK 1 (q + 1) (dhK 0 (q + 1) (z.1 ⟨(0, q + 1), by dsimp; omega⟩)) = 0
          have hc := LinearMap.congr_fun (hcommK 0 (q + 1)) (z.1 ⟨(0, q + 1), by dsimp; omega⟩)
          simp only [LinearMap.comp_apply] at hc
          have h0 := congrFun z.2 ⟨(0, q + 2), by dsimp; omega⟩
          rw [hdTotK_0 (q + 1) z.1, Pi.zero_apply] at h0
          rw [hc, h0, map_zero]⟩ : LinearMap.ker (dvK 1 (q + 1))) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨z.1 ⟨(1, q), Nat.add_comm 1 q⟩, ?_⟩
        have hd := congrFun z.2 ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩
        rw [hdTotK_1S q z.1] at hd
        exact (eq_of_sub_eq_zero (by rw [Pi.zero_apply] at hd; exact hd)).symm
      · intro c hc
        refine Quotient.inductionOn c (fun f hc => ?_) hc
        change Submodule.Quotient.mk (⟨dhK 0 (q + 1) f.1, by
          change dvK 1 (q + 1) (dhK 0 (q + 1) f.1) = 0
          have hc0 := LinearMap.congr_fun (hcommK 0 (q + 1)) f.1
          simp only [LinearMap.comp_apply] at hc0
          rw [hc0, f.2, map_zero]⟩ : LinearMap.ker (dvK 1 (q + 1))) = 0 at hc
        rw [Submodule.Quotient.mk_eq_zero] at hc
        obtain ⟨g, hg⟩ := hc
        let zval : TotK (q + 1) :=
          singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) f.1 +
          singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g
        have hz_ker : dTotK (q + 1) zval = 0 := by
          funext ⟨⟨p, r⟩, hpr⟩
          match p with
          | 0 =>
            have hr : r = q + 2 := by dsimp at hpr; omega
            subst hr
            rw [hdTotK_0 (q + 1)]
            change dvK 0 (q + 1)
              (singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) f.1 ⟨(0, q + 1), Nat.zero_add (q + 1)⟩ +
               singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g ⟨(0, q + 1), Nat.zero_add (q + 1)⟩) = 0
            rw [hsingleK_self (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1)) f.1,
              hsingleK_ne (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q)
                ⟨(0, q + 1), Nat.zero_add (q + 1)⟩ g (by dsimp; decide), add_zero]
            exact f.2
          | 1 =>
            have hr : r = q + 1 := by dsimp at hpr; omega
            subst hr
            rw [hdTotK_1S q]
            change dhK 0 (q + 1)
                (singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) f.1 ⟨(0, q + 1), Nat.zero_add (q + 1)⟩ +
                 singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g ⟨(0, q + 1), Nat.zero_add (q + 1)⟩) -
              dvK 1 q
                (singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) f.1 ⟨(1, q), Nat.add_comm 1 q⟩ +
                 singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g ⟨(1, q), Nat.add_comm 1 q⟩) = 0
            rw [hsingleK_self (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1)) f.1,
              hsingleK_ne (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q)
                ⟨(0, q + 1), Nat.zero_add (q + 1)⟩ g (by dsimp; decide),
              hsingleK_ne (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1))
                ⟨(1, q), Nat.add_comm 1 q⟩ f.1 (by dsimp; decide),
              hsingleK_self (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q) g,
              add_zero f.1, zero_add g, show dvK 1 q g = dhK 0 (q + 1) f.1 from hg, sub_self]
          | p' + 2 =>
            have := hKsub (p' + 2) r (by omega)
            exact Subsingleton.elim _ _
        refine ⟨Submodule.Quotient.mk ⟨zval, hz_ker⟩, ?_⟩
        change Submodule.Quotient.mk (⟨zval ⟨(0, q + 1), Nat.zero_add (q + 1)⟩, by
          have h := congrFun hz_ker ⟨(0, q + 2), by dsimp; omega⟩
          rwa [hdTotK_0 (q + 1) zval] at h⟩ : LinearMap.ker (dvK 0 (q + 1))) =
          Submodule.Quotient.mk f
        congr 1; apply Subtype.ext
        change singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) f.1 ⟨(0, q + 1), Nat.zero_add (q + 1)⟩ +
          singleK (n := q + 1) 1 q (Nat.add_comm 1 q) g ⟨(0, q + 1), Nat.zero_add (q + 1)⟩ = f.1
        rw [hsingleK_self (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1)) f.1,
          hsingleK_ne (n := q + 1) (p0 := 1) (q0 := q) (Nat.add_comm 1 q)
            ⟨(0, q + 1), Nat.zero_add (q + 1)⟩ g (by dsimp; decide), add_zero]
    · intro q
      refine le_antisymm ?_ ?_
      · rintro _ ⟨c, rfl⟩
        refine Quotient.inductionOn c fun f => ?_
        change Submodule.Quotient.mk (⟨singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) (dhK 0 (q + 1) f.1),
          hsingleK1_ker (q + 1) (dhK 0 (q + 1) f.1) (by
            have hc := LinearMap.congr_fun (hcommK 0 (q + 1)) f.1
            simp only [LinearMap.comp_apply] at hc
            rw [hc, f.2, map_zero])⟩ : LinearMap.ker (dTotK (q + 2))) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) f.1, ?_⟩
        funext ⟨⟨p, r⟩, hpr⟩
        match p with
        | 0 =>
          have hr : r = q + 2 := by dsimp at hpr; omega
          subst hr
          change dTotK (q + 1) (singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) f.1)
              ⟨(0, q + 2), by dsimp; omega⟩ =
            singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) (dhK 0 (q + 1) f.1)
              ⟨(0, q + 2), by dsimp; omega⟩
          rw [hdTotK_0 (q + 1),
            hsingleK_self (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1)) f.1,
            hsingleK_ne (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1))
              ⟨(0, q + 2), by dsimp; omega⟩ _ (by dsimp; decide)]
          exact f.2
        | 1 =>
          have hr : r = q + 1 := by dsimp at hpr; omega
          subst hr
          change dTotK (q + 1) (singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) f.1)
              ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩ =
            singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) (dhK 0 (q + 1) f.1)
              ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩
          rw [hdTotK_1S q,
            hsingleK_self (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1)) f.1,
            hsingleK_ne (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1))
              ⟨(1, q), Nat.add_comm 1 q⟩ f.1 (by dsimp; decide),
            hsingleK_self (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1)) _,
            map_zero, sub_zero]
        | p' + 2 =>
          have := hKsub (p' + 2) r (by omega)
          exact Subsingleton.elim _ _
      · intro c hc
        refine Quotient.inductionOn c (fun g hc => ?_) hc
        change Submodule.Quotient.mk (⟨singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1,
          hsingleK1_ker (q + 1) g.1 g.2⟩ : LinearMap.ker (dTotK (q + 2))) = 0 at hc
        rw [Submodule.Quotient.mk_eq_zero] at hc
        obtain ⟨w, hw⟩ := hc
        have hw0 : dvK 0 (q + 1) (w ⟨(0, q + 1), Nat.zero_add (q + 1)⟩) = 0 := by
          have h := congrFun hw ⟨(0, q + 2), by dsimp; omega⟩
          change dTotK (q + 1) w ⟨(0, q + 2), by dsimp; omega⟩ =
            singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1
              ⟨(0, q + 2), by dsimp; omega⟩ at h
          rw [hdTotK_0 (q + 1) w,
            hsingleK_ne (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1))
              ⟨(0, q + 2), by dsimp; omega⟩ g.1 (by dsimp; decide)] at h
          exact h
        have hw1 : dhK 0 (q + 1) (w ⟨(0, q + 1), Nat.zero_add (q + 1)⟩) -
            dvK 1 q (w ⟨(1, q), Nat.add_comm 1 q⟩) = g.1 := by
          have h := congrFun hw ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩
          change dTotK (q + 1) w ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩ =
            singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1
              ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩ at h
          rw [hdTotK_1S q w,
            hsingleK_self (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1)) g.1] at h
          exact h
        refine ⟨Submodule.Quotient.mk ⟨w ⟨(0, q + 1), Nat.zero_add (q + 1)⟩, hw0⟩, ?_⟩
        change Submodule.Quotient.mk (⟨dhK 0 (q + 1) (w ⟨(0, q + 1), Nat.zero_add (q + 1)⟩), by
          change dvK 1 (q + 1) (dhK 0 (q + 1) _) = 0
          have hc0 := LinearMap.congr_fun (hcommK 0 (q + 1)) (w ⟨(0, q + 1), Nat.zero_add (q + 1)⟩)
          simp only [LinearMap.comp_apply] at hc0
          rw [hc0, hw0, map_zero]⟩ : LinearMap.ker (dvK 1 (q + 1))) =
          Submodule.Quotient.mk g
        rw [Submodule.Quotient.eq]
        refine ⟨w ⟨(1, q), Nat.add_comm 1 q⟩, ?_⟩
        change dvK 1 q (w ⟨(1, q), Nat.add_comm 1 q⟩) =
          dhK 0 (q + 1) (w ⟨(0, q + 1), Nat.zero_add (q + 1)⟩) - g.1
        have := eq_add_of_sub_eq hw1
        rw [this]; abel
    · intro q
      refine le_antisymm ?_ ?_
      · rintro _ ⟨c, rfl⟩
        refine Quotient.inductionOn c fun g => ?_
        change Submodule.Quotient.mk
          (⟨singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1 ⟨(0, q + 2), by dsimp; omega⟩, by
            rw [hsingleK_ne (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1))
              ⟨(0, q + 2), by dsimp; omega⟩ g.1 (by dsimp; decide)]
            exact Submodule.zero_mem _⟩ : LinearMap.ker (dvK 0 (q + 2))) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨0, by
          change 0 = singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) g.1
            ⟨(0, q + 2), by dsimp; omega⟩
          exact (hsingleK_ne (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1))
            ⟨(0, q + 2), by dsimp; omega⟩ g.1 (by dsimp; decide)).symm⟩
      · intro c hc
        refine Quotient.inductionOn c (fun z hc => ?_) hc
        change Submodule.Quotient.mk (⟨z.1 ⟨(0, q + 2), by dsimp; omega⟩, by
          have h := congrFun z.2 ⟨(0, q + 3), by dsimp; omega⟩
          rwa [hdTotK_0 (q + 2) z.1] at h⟩ : LinearMap.ker (dvK 0 (q + 2))) = 0 at hc
        rw [Submodule.Quotient.mk_eq_zero] at hc
        obtain ⟨f, hf⟩ := hc
        have hf' : dvK 0 (q + 1) f = z.1 ⟨(0, q + 2), by dsimp; omega⟩ := hf
        let gval : K 1 (q + 1) := z.1 ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩ - dhK 0 (q + 1) f
        have hg_ker : dvK 1 (q + 1) gval = 0 := by
          change dvK 1 (q + 1) (z.1 ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩ - dhK 0 (q + 1) f) = 0
          rw [map_sub]
          have hd := congrFun z.2 ⟨(1, q + 2), Nat.add_comm 1 (q + 2)⟩
          rw [hdTotK_1S (q + 1) z.1, ← hf'] at hd
          have hc0 := LinearMap.congr_fun (hcommK 0 (q + 1)) f
          simp only [LinearMap.comp_apply] at hc0
          rw [← hc0] at hd
          rw [Pi.zero_apply] at hd
          have heq := eq_of_sub_eq_zero hd
          rw [heq, sub_self]
        refine ⟨Submodule.Quotient.mk ⟨gval, hg_ker⟩, ?_⟩
        change Submodule.Quotient.mk (⟨singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) gval,
          hsingleK1_ker (q + 1) gval hg_ker⟩ : LinearMap.ker (dTotK (q + 2))) =
          Submodule.Quotient.mk z
        rw [Submodule.Quotient.eq]
        refine ⟨singleK (n := q + 1) 0 (q + 1) (Nat.zero_add (q + 1)) (-f), ?_⟩
        funext ⟨⟨p, r⟩, hpr⟩
        match p with
        | 0 =>
          have hr : r = q + 2 := by dsimp at hpr; omega
          subst hr
          rw [hdTotK_0 (q + 1),
            hsingleK_self (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1)) (-f), map_neg]
          change -dvK 0 (q + 1) f =
            singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) gval ⟨(0, q + 2), Nat.zero_add (q + 2)⟩ -
              z.1 ⟨(0, q + 2), Nat.zero_add (q + 2)⟩
          rw [hsingleK_ne (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1))
            ⟨(0, q + 2), Nat.zero_add (q + 2)⟩ gval (by dsimp; decide), zero_sub, hf']
        | 1 =>
          have hr : r = q + 1 := by dsimp at hpr; omega
          subst hr
          rw [hdTotK_1S q,
            hsingleK_self (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1)) (-f),
            hsingleK_ne (n := q + 1) (p0 := 0) (q0 := q + 1) (Nat.zero_add (q + 1))
              ⟨(1, q), Nat.add_comm 1 q⟩ (-f) (by dsimp; decide),
            map_neg, map_zero, sub_zero]
          change -dhK 0 (q + 1) f =
            singleK (n := q + 2) 1 (q + 1) (Nat.add_comm 1 (q + 1)) gval
              ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩ -
              z.1 ⟨(1, q + 1), Nat.add_comm 1 (q + 1)⟩
          rw [hsingleK_self (n := q + 2) (p0 := 1) (q0 := q + 1) (Nat.add_comm 1 (q + 1)) gval]
          dsimp only [gval]; abel
        | p' + 2 =>
          have := hKsub (p' + 2) r (by omega)
          exact Subsingleton.elim _ _
  refine ⟨hTotQ_proj, hεTot_surj, hTotQ_exact0, hTotQ_exact, hdTotK2,
    fun n => ⟨eHom n, fun _ _ => rfl⟩, hHTot0_equiv, hHTotS_equiv,
    hfilt_anti, hfilt_zero, hfilt_top, hfilt_diff, hgr, hd1, hproj_deg, htwo_term⟩
