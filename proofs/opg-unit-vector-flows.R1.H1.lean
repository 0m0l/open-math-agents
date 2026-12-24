import OMAReductions.R_opg_unit_vector_flows_R1

/-!
A balanced signing by smoothing two incident edges at a time.
We work with signed incidence columns, allowing parallel edges and zero
columns (loops). At each contraction only one column is changed.
-/

open Finset

private theorem orientColumns {V E : Type} [DecidableEq V] [DecidableEq E]
    (S : Finset E) (F : E → V → ℤ)
    (edge : ∀ e ∈ S, ∃ x y : V, ∀ v,
      F e v = (if x = v then 1 else 0) - (if y = v then 1 else 0))
    (parity : ∀ v, (∑ e ∈ S, F e v) % 2 = 0) :
    ∃ w : E → ℤ, (∀ e, w e = 1 ∨ w e = -1) ∧
      ∀ v, ∑ e ∈ S, F e v * w e = 0 := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨e,he⟩
    · subst S
      exact ⟨fun _ => 1,fun _ => Or.inl rfl,by simp⟩
    let T := S.erase e
    have total (v) : (∑ i ∈ T, F i v) + F e v = ∑ i ∈ S, F i v :=
      sum_erase_add S (fun i => F i v) he
    obtain ⟨x,y,fe⟩ := edge e he
    by_cases loop : x = y
    · have z (v) : F e v = 0 := by simp [fe,loop]
      have par (v) : (∑ i ∈ T, F i v) % 2 = 0 := by
        have h := parity v
        rw [← total v,z,add_zero] at h
        exact h
      obtain ⟨w,hw,bal⟩ := ih T (erase_ssubset he) F
        (fun i hi => edge i (mem_erase.mp hi).2) par
      refine ⟨w,hw,fun v => ?_⟩
      rw [← sum_erase_add S (fun i => F i v * w i) he,z,zero_mul,add_zero]
      exact bal v
    have ex : ∃ b ∈ T, F b x ≠ 0 := by
      by_contra! none
      have h := parity x
      rw [← total x,sum_eq_zero none,fe] at h
      simp [Ne.symm loop] at h
    obtain ⟨b,hb,touch⟩ := ex
    obtain ⟨u,z,fb⟩ := edge b (mem_erase.mp hb).2
    -- Choose the sign so the two incidences at x cancel.
    obtain ⟨c,hc,shape⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
        ∃ l r : V, ∀ v, F b v + c * F e v =
          (if l = v then 1 else 0) - (if r = v then 1 else 0) := by
      by_cases hu : u = x
      · refine ⟨-1,Or.inr rfl,y,z,fun v => ?_⟩
        rw [fb,fe,hu]
        ring
      · have hz : z = x := by
          by_contra h
          simp [fb,hu,h] at touch
        refine ⟨1,Or.inl rfl,u,y,fun v => ?_⟩
        rw [fb,fe,hz]
        ring
    let G := fun i v => F i v + if i = b then c * F e v else 0
    have form (i) (hi : i ∈ T) : ∃ l r : V, ∀ v,
        G i v = (if l = v then 1 else 0) - (if r = v then 1 else 0) := by
      by_cases h : i = b
      · subst i
        simpa [G] using shape
      · simpa only [G,if_neg h,add_zero] using edge i (mem_erase.mp hi).2
    have merge (w : E → ℤ) (v : V) :
        (∑ i ∈ T, G i v * w i) = (∑ i ∈ T, F i v * w i) + c * F e v * w b := by
      simp only [G,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',if_pos hb]
    have par (v) : (∑ i ∈ T, G i v) % 2 = 0 := by
      have h := parity v
      rw [← total v] at h
      have m := merge (fun _ => 1) v
      simp only [mul_one] at m
      rw [m]
      rcases hc with hc|hc <;> rw [hc] <;> omega
    obtain ⟨w,hw,bal⟩ := ih T (erase_ssubset he) G form par
    let W (i : E) := if i = e then c * w b else w i
    refine ⟨W,fun i => ?_,fun v => ?_⟩
    · by_cases h : i = e
      · rcases hc with hc|hc <;> rcases hw b with h'|h' <;> simp [W,h,hc,h']
      · simpa [W,h] using hw i
    · have eq : (∑ i ∈ T, F i v * W i) = ∑ i ∈ T, F i v * w i := by
        exact sum_congr rfl fun i hi => by rw [show W i = w i from if_neg (mem_erase.mp hi).1]
      rw [← sum_erase_add S (fun i => F i v * W i) he]
      change (∑ i ∈ T, F i v * W i) + F e v * W e = 0
      rw [eq,show W e = c * w b from if_pos rfl,← mul_assoc,mul_comm (F e v) c,
        ← merge w v,bal]

theorem OMA.solution : OMA.R_opg_unit_vector_flows_R1.H1 := by
  intro m n _ _ src tgt _ _ even
  let F : Fin n → Fin m → ℤ := fun e v =>
    (if tgt e = v then 1 else 0) - (if src e = v then 1 else 0)
  have par (v : Fin m) : (∑ e, F e v) % 2 = 0 := by
    obtain ⟨k,hk⟩ := even v
    simp only [F,sum_sub_distrib,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
    omega
  obtain ⟨w,hw,bal⟩ := orientColumns univ F
    (fun e _ => ⟨tgt e,src e,fun _ => rfl⟩) par
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have norm : ‖u‖ = 1 := by simp [u,EuclideanSpace.single,PiLp.norm_single]
  refine ⟨fun e => w e • u,fun e => ?_,fun v => ?_⟩
  · rcases hw e with h|h <;> simp [h,norm]
  · have h := bal v
    simp only [F,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
      ← Finset.sum_filter,sub_eq_zero] at h
    rw [← Finset.sum_smul,← Finset.sum_smul,h]

