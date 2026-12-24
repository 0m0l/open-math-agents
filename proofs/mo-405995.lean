import OMAStatements.S_mo_405995

open Set CategoryTheory Opposite Limits
open OMA.S_mo_405995

/-- Uniformity in the parameter gives precisely the sampled image of the
continuous-path space. This is the analytic step of the condensed quotient
calculation, for any dense subset of the time interval. -/
theorem sampled_lift_iff
    {I S V : Type*} [MetricSpace I] [CompactSpace I]
    [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MetricSpace V] [CompleteSpace V] {D : Set I} (hD : Dense D)
    (u : D → C(S, V)) :
    (∃ H : C(S, C(I, V)), ∀ (s : S) (d : D), H s d = u d s) ↔
      UniformContinuous u := by
  let swap : C(I × S, S × I) := ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩
  let swap' : C(S × I, I × S) := ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩
  constructor
  · rintro ⟨H, hH⟩
    let g : C(I, C(S, V)) := (H.uncurry.comp swap).curry
    have eq : u = fun (d : D) => g (d : I) := by
      funext d
      ext s
      exact (hH s d).symm
    rw [eq]
    exact (CompactSpace.uniformContinuous_of_continuous g.continuous).comp uniformContinuous_subtype_val
  · intro hu
    let g : C(I, C(S, V)) := ⟨hD.extend u, (hD.uniformContinuous_extend hu).continuous⟩
    refine ⟨(g.uncurry.comp swap').curry, ?_⟩
    intro s d
    change hD.extend u d s = u d s
    rw [hD.extend_of_ind hu]

theorem dense_dyadicTimes : Dense dyadicTimes := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  let b : ℝ := 2 ^ k
  let m := ⌊(x : ℝ) * b⌋₊
  have hb : 0 < b := by dsimp [b]; positivity
  have hmb : (m : ℝ) ≤ (x : ℝ) * b :=
    Nat.floor_le (mul_nonneg x.2.1 hb.le)
  have hgap : (x : ℝ) * b < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) / b ≤ (x : ℝ) := (div_le_iff₀ hb).2 hmb
  have hs : 1 < ε * b := by simpa [b, mul_comm] using (div_lt_iff₀ hε).1 hk
  let y : ↥unitInterval :=
    ⟨(m : ℝ) / b, div_nonneg (Nat.cast_nonneg m) hb.le, hle.trans x.2.2⟩
  refine ⟨y, ⟨k, m, rfl⟩, ?_⟩
  change dist (x : ℝ) ((m : ℝ) / b) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle), sub_lt_iff_lt_add]
  have hh : (x : ℝ) * b < (m : ℝ) + ε * b := by linarith
  calc
    (x : ℝ) < ((m : ℝ) + ε * b) / b := (lt_div_iff₀ hb).2 hh
    _ = ε + (m : ℝ) / b := by field_simp; ring

theorem relation_iff (n : ℕ) (S : CompHaus) (u v : Samples n S) :
    PathRelation n S u v ↔ ModulusRelation n S u v :=
  sampled_lift_iff dense_dyadicTimes (fun t => u t - v t)


theorem restrictToGrids_bijective (n : ℕ) (S : CompHaus) :
    Function.Bijective (restrictToGrids n S) := by
  constructor
  · intro u v huv
    funext t
    obtain ⟨d, hd⟩ := t.2
    exact congrArg (fun g : GridSystem n S => g.1 d ⟨t, hd⟩) huv
  · intro g
    have atLevel (t : dyadicTimes) : ∃ d, ∃ x : Grid d, x.1 = t := by
      obtain ⟨d, hd⟩ := t.2
      exact ⟨d, ⟨t, hd⟩, rfl⟩
    choose d x hx using atLevel
    refine ⟨fun t => g.1 (d t) (x t), Subtype.ext ?_⟩
    funext e t
    change g.1 (d t.1) (x t.1) = g.1 e t
    rcases le_total (d t.1) e with h | h
    · have he : gridIncl h (x t.1) = t := Subtype.ext (hx t.1)
      simpa only [he] using (g.2 _ _ h (x t.1)).symm
    · have he : gridIncl h t = x t.1 := Subtype.ext (hx t.1).symm
      simpa only [he] using g.2 _ _ h t

noncomputable section

def sampleSection {n : ℕ} {S : CompHaus} (u : Samples n S) :
    (sampleSheaf n).obj.obj (op S) := by
  change C(S, ULift.{1} (SampleValues n))
  exact ⟨fun s => ⟨fun t => u t s⟩,
    continuous_uliftUp.comp (continuous_pi fun t => (u t).continuous)⟩

theorem getSamples_section {n : ℕ} {S : CompHaus} (u : Samples n S) :
    getSamples (sampleSection u) = u := by
  funext t
  apply ContinuousMap.ext
  intro s
  rfl

theorem sampleSection_get {n : ℕ} {S : CompHaus}
    (u : (sampleSheaf n).obj.obj (op S)) : sampleSection (getSamples u) = u := by
  apply ContinuousMap.ext
  intro s
  rfl

def actionSection {n : ℕ} {S : CompHaus} (v : Samples n S) (H : C(S, Paths n)) :
    (actionSheaf n).obj.obj (op S) := by
  change C(S, ULift.{1} (SampleValues n × Paths n))
  exact ⟨fun s => ⟨(fun t => v t s, H s)⟩, continuous_uliftUp.comp
    ((continuous_pi fun t => (v t).continuous).prodMk H.continuous)⟩

theorem modulus_iff_orbit (n : ℕ) (S : CompHaus)
    (u v : (sampleSheaf n).obj.obj (op S)) :
    ModulusRelation n S (getSamples u) (getSamples v) ↔
      ∃ a : (actionSheaf n).obj.obj (op S),
        (projection n).hom.app (op S) a = v ∧ (translation n).hom.app (op S) a = u := by
  rw [← relation_iff]
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨actionSection (getSamples v) H, sampleSection_get v, ?_⟩
    change C(S, ULift.{1} (SampleValues n)) at u v
    apply ContinuousMap.ext
    intro s
    apply ULift.ext
    funext t
    change (v s).down t + H s t = (u s).down t
    change (↥S) at s
    have hs : H s t = (u s).down t - (v s).down t := hH s t
    rw [hs]
    abel
  · rintro ⟨a, rfl, rfl⟩
    change C(S, ULift.{1} (SampleValues n × Paths n)) at a
    refine ⟨⟨fun s => (a s).down.2,
      continuous_snd.comp (continuous_uliftDown.comp a.continuous)⟩, ?_⟩
    intro s t
    change (a s).down.2 t = ((a s).down.1 t + (a s).down.2 t) - (a s).down.1 t
    abel

theorem quotient_coequalizes (n : ℕ) :
    projection n ≫ quotientMap n = translation n ≫ quotientMap n := by
  have h : (translation n).hom ≫ modulusQuotientMap n =
      (projection n).hom ≫ modulusQuotientMap n := by
    ext1
    funext S
    ext a
    apply ULift.ext
    apply Quotient.sound
    exact (modulus_iff_orbit n S.unop _ _).mpr ⟨a, rfl, rfl⟩
  apply Sheaf.hom_ext
  change (projection n).hom ≫ (modulusQuotientMap n ≫ toSheafify _ _) =
    (translation n).hom ≫ (modulusQuotientMap n ≫ toSheafify _ _)
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ toSheafify (coherentTopology CompHaus) (modulusPresheaf n)) h.symm

def quotientDescRaw (n : ℕ) (s : Cofork (projection n) (translation n)) :
    modulusPresheaf n ⟶ s.pt.obj where
  app S := ↾fun x => Quotient.lift
    (fun u => s.π.hom.app S (sampleSection u)) (by
      intro u v huv
      have h : ModulusRelation n S.unop (getSamples (sampleSection u))
          (getSamples (sampleSection v)) := by
        change ModulusRelation n S.unop u v at huv
        simpa only [getSamples_section] using huv
      obtain ⟨a, hp, ht⟩ := (modulus_iff_orbit n S.unop _ _).mp h
      have eq := congrArg (fun f : actionSheaf n ⟶ s.pt => f.hom.app S a) s.condition
      change s.π.hom.app S ((projection n).hom.app S a) =
        s.π.hom.app S ((translation n).hom.app S a) at eq
      rw [hp, ht] at eq
      exact eq.symm) x.down
  naturality S T f := by
    ext ⟨x⟩
    induction x using Quotient.inductionOn with
    | h u =>
      exact NatTrans.naturality_apply s.π.hom f (sampleSection u)

theorem modulusQuotientMap_desc (n : ℕ) (s : Cofork (projection n) (translation n)) :
    modulusQuotientMap n ≫ quotientDescRaw n s = s.π.hom := by
  ext1
  funext S
  ext u
  change s.π.hom.app S (sampleSection (getSamples u)) = s.π.hom.app S u
  rw [sampleSection_get]

def quotientDesc (n : ℕ) (s : Cofork (projection n) (translation n)) :
    modulusSheaf n ⟶ s.pt :=
  ⟨sheafifyLift _ (quotientDescRaw n s) s.pt.property⟩

def quotientIsColimit (n : ℕ) :
    IsColimit (Cofork.ofπ (quotientMap n) (quotient_coequalizes n)) := by
  refine Cofork.IsColimit.mk _ (quotientDesc n) ?_ ?_
  · intro s
    apply Sheaf.hom_ext
    change (modulusQuotientMap n ≫ toSheafify _ _) ≫
      sheafifyLift _ (quotientDescRaw n s) s.pt.property = s.π.hom
    rw [Category.assoc, toSheafify_sheafifyLift, modulusQuotientMap_desc]
  · intro s m hm
    change modulusSheaf n ⟶ s.pt at m
    apply Sheaf.hom_ext
    apply sheafifyLift_unique
    have hf := congrArg (fun f : sampleSheaf n ⟶ s.pt => f.hom) hm
    change (modulusQuotientMap n ≫ toSheafify _ _) ≫ m.hom = s.π.hom at hf
    rw [Category.assoc] at hf
    ext1
    funext S
    ext ⟨x⟩
    induction x using Quotient.inductionOn with
    | h u =>
      have he := congrArg (fun f : (sampleSheaf n).obj ⟶ s.pt.obj =>
        f.app S (sampleSection u)) hf
      change (toSheafify _ _ ≫ m.hom).app S
        ⟨Quotient.mk _ (getSamples (sampleSection u))⟩ = s.π.hom.app S (sampleSection u) at he
      change (toSheafify _ _ ≫ m.hom).app S
        ⟨Quotient.mk _ u⟩ = s.π.hom.app S (sampleSection u)
      simpa only [getSamples_section] using he

theorem OMA.solution : type_of% @OMA.S_mo_405995.main := by
  intro n
  refine ⟨?_, relation_iff n, quotient_coequalizes n, ⟨quotientIsColimit n⟩⟩
  intro S
  exact (restrictToGrids_bijective n S).comp
    ⟨Function.LeftInverse.injective sampleSection_get,
      Function.RightInverse.surjective getSamples_section⟩
