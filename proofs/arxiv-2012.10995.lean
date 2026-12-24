import OMAStatements.S_arxiv_2012_10995

open OMA.S_arxiv_2012_10995

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10995.main := by
  intro S T inc
  let normal : (qRange S T inc).Normal := ⟨fun n hn g => by
    have hc : g * n = n * g := by
      funext j
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (g j)
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (n j)
      rw [Pi.mul_apply, Pi.mul_apply, ← ha, ← hb, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_mul, mul_comm]
    have hd : n * g * g⁻¹ = n := funext fun j => mul_inv_cancel_right (n j) (g j)
    rwa [hc, hd]⟩
  let f : (T → Fin 3 → ℂˣ) →* (T → Gtilde) :=
    MonoidHom.pi fun j => (QuotientGroup.mk' diagEmb.range).comp
      (Pi.evalMonoidHom (fun _ : T => Fin 3 → ℂˣ) j)
  let F := (QuotientGroup.mk' (qRange S T inc)).comp f
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    choose φ hφ using fun j => QuotientGroup.mk_surjective (x j)
    exact ⟨φ, congrArg (QuotientGroup.mk' (qRange S T inc)) (show f φ = x from funext hφ)⟩
  have hk : (gaugeHom S T inc).range = F.ker := by
    ext φ
    rw [MonoidHom.mem_ker]
    change _ ↔ (QuotientGroup.mk (f φ) : (T → Gtilde) ⧸ qRange S T inc) = 1
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨⟨α, β⟩, rfl⟩
      refine ⟨α, ?_⟩
      funext j
      symm
      apply QuotientGroup.eq_iff_div_mem.mpr
      refine ⟨β j, ?_⟩
      funext a
      change β j = β j * α (inc j a) / α (inc j a)
      rw [mul_div_cancel_right]
    · rintro ⟨α, hα⟩
      have h (j : T) : φ j / (fun a => α (inc j a)) ∈ diagEmb.range :=
        QuotientGroup.eq_iff_div_mem.mp (congrFun hα.symm j)
      choose β hβ using fun j => MonoidHom.mem_range.mp (h j)
      refine ⟨(α, β), ?_⟩
      funext j a
      exact (eq_div_iff_mul_eq'.mp (show β j = φ j a / α (inc j a) from congrFun (hβ j) a))
  exact ⟨QuotientGroup.liftEquiv _ hs hk, fun _ => rfl⟩
