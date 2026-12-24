import OMAStatements.S_mo_223580
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_223580.Pf

open OMA.S_mo_223580

/-- coboundary of a 1-cochain -/
def cob (G : GroupData) (f : G.carrier → Int) : G.carrier → G.carrier → Int :=
  fun a b => f b - f (G.mul a b) + f a

theorem eval1_barD2 (G : GroupData) (f : G.carrier → Int) (z : BarChain2 G) :
    evalChain1 G f (barD2 G z) = evalChain2 G (cob G f) z := by
  induction z with
  | nil => rfl
  | cons t z ih =>
    obtain ⟨k, a, b⟩ := t
    simp only [barD2, evalChain1, evalChain2, ih, cob]
    ring

theorem cycle_iff (G : GroupData) (z : BarChain2 G) :
    IsBarCycle2 G z ↔ ∀ f, evalChain2 G (cob G f) z = 0 := by
  unfold IsBarCycle2 IsZeroChain1
  simp only [eval1_barD2]

theorem eval2_append (G : GroupData) (c : G.carrier → G.carrier → Int) (z1 z2 : BarChain2 G) :
    evalChain2 G c (z1 ++ z2) = evalChain2 G c z1 + evalChain2 G c z2 := by
  induction z1 with
  | nil => simp [evalChain2]
  | cons t z ih =>
    obtain ⟨k, a, b⟩ := t
    simp only [List.cons_append, evalChain2, ih]
    ring

theorem eval2_scale (G : GroupData) (c : G.carrier → G.carrier → Int) (k : Int)
    (z : BarChain2 G) : evalChain2 G c (scaleChain2 k z) = k * evalChain2 G c z := by
  induction z with
  | nil => simp [evalChain2, scaleChain2]
  | cons t z ih =>
    obtain ⟨j, a, b⟩ := t
    simp only [scaleChain2, List.map_cons, evalChain2] at ih ⊢
    rw [ih]
    ring

theorem eval2_congr (G : GroupData) (c c' : G.carrier → G.carrier → Int)
    (h : ∀ a b, c a b = c' a b) (z : BarChain2 G) : evalChain2 G c z = evalChain2 G c' z := by
  have : c = c' := funext fun a => funext fun b => h a b
  rw [this]

theorem eval2_lin (G : GroupData) (c c' : G.carrier → G.carrier → Int) (m n : Int)
    (z : BarChain2 G) :
    evalChain2 G (fun x y => m * c x y + n * c' x y) z =
      m * evalChain2 G c z + n * evalChain2 G c' z := by
  induction z with
  | nil => simp [evalChain2]
  | cons t z ih =>
    obtain ⟨j, a, b⟩ := t
    simp only [evalChain2] at ih ⊢
    rw [ih]
    ring

theorem eval2_push {G H : GroupData} (f : GroupHom G H) (c : H.carrier → H.carrier → Int)
    (z : BarChain2 G) :
    evalChain2 G (pullbackCocycle2 f c) z = evalChain2 H c (pushChain2 f z) := by
  induction z with
  | nil => rfl
  | cons t z ih =>
    obtain ⟨j, a, b⟩ := t
    simp only [pushChain2, List.map_cons, evalChain2] at ih ⊢
    rw [ih]
    rfl

theorem cob_cocycle (G : GroupData) (f : G.carrier → Int) : IsCocycle2 G (cob G f) := by
  intro a b d
  simp only [cob, G.mul_assoc]
  ring

theorem eval2_barD3 (G : GroupData) (c : G.carrier → G.carrier → Int) (hc : IsCocycle2 G c)
    (w : BarChain3 G) : evalChain2 G c (barD3 G w) = 0 := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨k, a, b, d⟩ := t
    simp only [barD3, evalChain2, ih]
    have := hc a b d
    linear_combination k * this

theorem cycle_scale (G : GroupData) (k : Int) (z : BarChain2 G) (h : IsBarCycle2 G z) :
    IsBarCycle2 G (scaleChain2 k z) := by
  rw [cycle_iff] at h ⊢
  intro f; rw [eval2_scale, h f, mul_zero]

theorem cycle_add (G : GroupData) (z1 z2 : BarChain2 G) (h1 : IsBarCycle2 G z1)
    (h2 : IsBarCycle2 G z2) : IsBarCycle2 G (addChain2 z1 z2) := by
  rw [cycle_iff] at h1 h2 ⊢
  intro f; rw [addChain2, eval2_append, h1 f, h2 f, add_zero]

theorem part1 : (∀ (G : GroupData),
      (∀ w : BarChain3 G, IsBarCycle2 G (barD3 G w)) ∧
      (∀ c z, IsCocycle2 G c → IsBarBoundary2 G z → evalChain2 G c z = 0) ∧
      (∀ c z, IsCoboundary2 G c → IsBarCycle2 G z → evalChain2 G c z = 0)) := by
  intro G
  refine ⟨fun w => (cycle_iff G _).mpr fun f => eval2_barD3 G _ (cob_cocycle G f) w,
    fun c z hc ⟨w, hw⟩ => by rw [hw c]; exact eval2_barD3 G c hc w,
    fun c z ⟨f, hf⟩ hz => ?_⟩
  rw [cycle_iff] at hz
  rw [eval2_congr G c (cob G f) hf]
  exact hz f

theorem part2 : (∀ (G H : GroupData) (f : GroupHom G H),
      (∀ z, IsBarCycle2 G z → IsBarCycle2 H (pushChain2 f z)) ∧
      (∀ c, IsCocycle2 H c → IsCocycle2 G (pullbackCocycle2 f c)) ∧
      (∀ c z, evalChain2 G (pullbackCocycle2 f c) z = evalChain2 H c (pushChain2 f z))) := by
  intro G H f
  refine ⟨fun z hz => ?_, fun c hc a b d => ?_, fun c z => eval2_push f c z⟩
  · rw [cycle_iff] at hz ⊢
    intro g
    rw [← eval2_push]
    have := hz (fun x => g (f.toFun x))
    rw [← this]
    apply eval2_congr
    intro a b
    simp only [pullbackCocycle2, cob, f.map_mul]
  · have := hc (f.toFun a) (f.toFun b) (f.toFun d)
    simp only [pullbackCocycle2, f.map_mul]
    exact this

theorem comm_cob (G : GroupData) (f : G.carrier → Int) (a b : G.carrier) :
    evalChain2 G (cob G f) (commBarChain G a b) = - f (groupComm G a b) := by
  simp only [commBarChain, evalChain2, cob, G.mul_inv, G.one_mul, groupComm]
  ring

theorem surf_aux (G : GroupData) (f : G.carrier → Int) (pairs : List (G.carrier × G.carrier)) :
    ∀ acc, evalChain2 G (cob G f) (surfaceBarChainAux G acc pairs) =
      f acc - f (commProdAux G acc pairs) := by
  induction pairs with
  | nil => intro acc; simp [surfaceBarChainAux, commProdAux, evalChain2]
  | cons p rest ih =>
    intro acc
    obtain ⟨a, b⟩ := p
    simp only [surfaceBarChainAux, commProdAux, eval2_append, comm_cob, ih]
    simp only [evalChain2, cob]
    ring

theorem part3 : (∀ (G : GroupData),
      (∀ pairs : List (G.carrier × G.carrier),
        commProdAux G G.one pairs = G.one → IsBarCycle2 G (surfaceBarCycle G pairs)) ∧
      (∀ a b : G.carrier, G.mul a b = G.mul b a → IsBarCycle2 G (torusBarCycle G a b))) := by
  intro G
  refine ⟨fun pairs h => ?_, fun a b h => ?_⟩
  · rw [cycle_iff]
    intro f
    rw [surfaceBarCycle, surf_aux, h, sub_self]
  · rw [cycle_iff]
    intro f
    simp only [torusBarCycle, evalChain2, cob, h]
    ring

theorem sum_k (G : GroupData) (z : BarChain2 G) (hz : IsBarCycle2 G z) :
    evalChain2 G (fun _ _ => 1) z = 0 := by
  rw [cycle_iff] at hz
  rw [← hz (fun _ => 1)]
  apply eval2_congr
  intro a b
  simp [cob]

theorem part4 : (∀ (F G Gsp : GroupData) (ι : GroupHom F G) (ρ : GroupHom G Gsp)
      (σSp : Gsp.carrier → Gsp.carrier → Int) (z : BarChain2 F),
      (∀ x : F.carrier, ρ.toFun (ι.toFun x) = Gsp.one) →
      IsBarCycle2 F z →
      evalChain2 G (pullbackCocycle2 ρ σSp) (pushChain2 ι z) = 0) := by
  intro F G Gsp ι ρ σSp z h hz
  rw [← eval2_push]
  have e1 : evalChain2 F (pullbackCocycle2 ι (pullbackCocycle2 ρ σSp)) z =
      evalChain2 F (fun x y => σSp Gsp.one Gsp.one * (fun _ _ => (1 : Int)) x y +
        0 * (fun _ _ => (1 : Int)) x y) z := by
    apply eval2_congr
    intro a b
    simp only [pullbackCocycle2, h]
    ring
  rw [e1, eval2_lin, sum_k F z hz]
  ring

theorem part5 : (∀ (G : GroupData) (e σ : G.carrier → G.carrier → Int) (z1 z2 : BarChain2 G),
      IsCocycle2 G e → IsCocycle2 G σ →
      IsBarCycle2 G z1 → IsBarCycle2 G z2 →
      let a := evalChain2 G e z1
      let b := evalChain2 G e z2
      let c := evalChain2 G σ z1
      let d := evalChain2 G σ z2
      let det := a * d - b * c
      (det ≠ 0 →
        (∀ m n : Int, IsBarBoundary2 G (addChain2 (scaleChain2 m z1) (scaleChain2 n z2)) →
          m = 0 ∧ n = 0) ∧
        (∀ m n : Int, IsCoboundary2 G (fun x y => m * e x y + n * σ x y) →
          m = 0 ∧ n = 0)) ∧
      ((det = 1 ∨ det = -1) →
        ∃ ze zσ : BarChain2 G,
          IsBarCycle2 G ze ∧ IsBarCycle2 G zσ ∧
          evalChain2 G e ze = 1 ∧ evalChain2 G σ ze = 0 ∧
          evalChain2 G e zσ = 0 ∧ evalChain2 G σ zσ = 1)) := by
  intro G e σ z1 z2 he hσ hz1 hz2 a b c d det
  have evc : ∀ (k : G.carrier → G.carrier → Int) (m n : Int),
      evalChain2 G k (addChain2 (scaleChain2 m z1) (scaleChain2 n z2)) =
        m * evalChain2 G k z1 + n * evalChain2 G k z2 := by
    intro k m n
    rw [addChain2, eval2_append, eval2_scale, eval2_scale]
  have solve : ∀ m n : Int, det ≠ 0 → m * a + n * b = 0 → m * c + n * d = 0 → m = 0 ∧ n = 0 := by
    intro m n hdet h1 h2
    have hm : m * det = 0 := by
      show m * (a * d - b * c) = 0
      linear_combination d * h1 - b * h2
    have hn : n * det = 0 := by
      show n * (a * d - b * c) = 0
      linear_combination a * h2 - c * h1
    exact ⟨(mul_eq_zero.mp hm).resolve_right hdet, (mul_eq_zero.mp hn).resolve_right hdet⟩
  have solve' : ∀ m n : Int, det ≠ 0 → m * a + n * c = 0 → m * b + n * d = 0 →
      m = 0 ∧ n = 0 := by
    intro m n hdet h1 h2
    have hm : m * det = 0 := by
      show m * (a * d - b * c) = 0
      linear_combination d * h1 - c * h2
    have hn : n * det = 0 := by
      show n * (a * d - b * c) = 0
      linear_combination a * h2 - b * h1
    exact ⟨(mul_eq_zero.mp hm).resolve_right hdet, (mul_eq_zero.mp hn).resolve_right hdet⟩
  refine ⟨fun hdet => ⟨fun m n ⟨w, hw⟩ => ?_, fun m n ⟨f, hf⟩ => ?_⟩, fun hdet => ?_⟩
  · have h1 := hw e
    have h2 := hw σ
    rw [evc, eval2_barD3 G _ he] at h1
    rw [evc, eval2_barD3 G _ hσ] at h2
    exact solve m n hdet h1 h2
  · have k1 : ∀ z, IsBarCycle2 G z → m * evalChain2 G e z + n * evalChain2 G σ z = 0 := by
      intro z hz
      rw [← eval2_lin, eval2_congr G _ (cob G f) hf]
      exact (cycle_iff G z).mp hz f
    exact solve' m n hdet (k1 z1 hz1) (k1 z2 hz2)
  · have hsq : det * det = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
    refine ⟨addChain2 (scaleChain2 (d * det) z1) (scaleChain2 (-c * det) z2),
      addChain2 (scaleChain2 (-b * det) z1) (scaleChain2 (a * det) z2),
      cycle_add G _ _ (cycle_scale G _ _ hz1) (cycle_scale G _ _ hz2),
      cycle_add G _ _ (cycle_scale G _ _ hz1) (cycle_scale G _ _ hz2), ?_, ?_, ?_, ?_⟩
    · rw [evc]
      show d * det * a + -c * det * b = 1
      rw [← hsq]; show _ = det * (a * d - b * c); ring
    · rw [evc]
      show d * det * c + -c * det * d = 0
      ring
    · rw [evc]
      show -b * det * a + a * det * b = 0
      ring
    · rw [evc]
      show -b * det * c + a * det * d = 1
      rw [← hsq]; show _ = det * (a * d - b * c); ring

theorem two_dvd_T (x : Int) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
  apply Int.mul_ediv_cancel'
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · have : (2 : Int) ∣ x := Int.dvd_of_emod_eq_zero h
    exact Dvd.dvd.mul_right this _
  · have : (2 : Int) ∣ x - 1 := by omega
    exact Dvd.dvd.mul_left this _

theorem euler_cocycle : IsCocycle2 modelGammaGroup modelEulerCocycle := by
  intro a b d
  obtain ⟨⟨x1, y1, z1⟩, u1, v1⟩ := a
  obtain ⟨⟨x2, y2, z2⟩, u2, v2⟩ := b
  obtain ⟨⟨x3, y3, z3⟩, u3, v3⟩ := d
  show heisEulerCocycle ⟨x2, y2, z2⟩ ⟨x3, y3, z3⟩ -
      heisEulerCocycle (heis3Mul ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩) ⟨x3, y3, z3⟩ +
      heisEulerCocycle ⟨x1, y1, z1⟩ (heis3Mul ⟨x2, y2, z2⟩ ⟨x3, y3, z3⟩) -
      heisEulerCocycle ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ = 0
  simp only [heisEulerCocycle, heis3Mul]
  have h1 := two_dvd_T x1
  have h2 := two_dvd_T x2
  have h12 := two_dvd_T (x1 + x2)
  have key : (x1 + x2) * (x1 + x2 - 1) / 2 = x1 * (x1 - 1) / 2 + x2 * (x2 - 1) / 2 + x1 * x2 := by
    have : 2 * ((x1 + x2) * (x1 + x2 - 1) / 2) =
        2 * (x1 * (x1 - 1) / 2 + x2 * (x2 - 1) / 2 + x1 * x2) := by
      rw [h12, mul_add, mul_add, h1, h2]; ring
    omega
  rw [key]
  ring

theorem meyer_cocycle : IsCocycle2 z2Group baseMeyerCocycle := by
  intro a b d
  show b.1 * d.2 - (a.1 + b.1) * d.2 + a.1 * (b.2 + d.2) - a.1 * b.2 = 0
  ring

instance decEqGamma : DecidableEq modelGammaGroup.carrier :=
  (inferInstance : DecidableEq ModelGamma)

theorem part6 : ((∃ x y : ModelGamma, modelGammaGroup.mul x y ≠ modelGammaGroup.mul y x) ∧
     (∀ x : Heis3, modelSpRep.toFun (modelFiberIncl.toFun x) = z2Group.one) ∧
     IsCocycle2 modelGammaGroup modelEulerCocycle ∧
     IsCocycle2 z2Group baseMeyerCocycle ∧
     (let p1 := (⟨⟨1, 0, 0⟩, 0, 0⟩ : ModelGamma)
      let q1 := (⟨⟨0, 2, 0⟩, 0, 0⟩ : ModelGamma)
      let p2 := (⟨⟨2, 0, 0⟩, 0, 0⟩ : ModelGamma)
      let q2 := (⟨⟨0, -1, 0⟩, 0, 0⟩ : ModelGamma)
      groupComm modelGammaGroup p1 q1 ≠ modelGammaGroup.one ∧
      groupComm modelGammaGroup p2 q2 ≠ modelGammaGroup.one ∧
      commProdAux modelGammaGroup modelGammaGroup.one modelFiberSurfacePairs = modelGammaGroup.one) ∧
     (let zFiber := surfaceBarCycle modelGammaGroup modelFiberSurfacePairs
      let zBase := torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB
      let σΓ := pullbackCocycle2 modelSpRep baseMeyerCocycle
      IsBarCycle2 modelGammaGroup zFiber ∧
      IsBarCycle2 modelGammaGroup zBase ∧
      evalChain2 modelGammaGroup modelEulerCocycle zFiber = -1 ∧
      evalChain2 modelGammaGroup σΓ zFiber = 0 ∧
      evalChain2 modelGammaGroup modelEulerCocycle zBase = 0 ∧
      evalChain2 modelGammaGroup σΓ zBase = 1 ∧
      (∃ ze zσ : BarChain2 modelGammaGroup,
        IsBarCycle2 modelGammaGroup ze ∧ IsBarCycle2 modelGammaGroup zσ ∧
        evalChain2 modelGammaGroup modelEulerCocycle ze = 1 ∧
        evalChain2 modelGammaGroup σΓ ze = 0 ∧
        evalChain2 modelGammaGroup modelEulerCocycle zσ = 0 ∧
        evalChain2 modelGammaGroup σΓ zσ = 1))) := by
  have hprod : commProdAux modelGammaGroup modelGammaGroup.one modelFiberSurfacePairs =
      modelGammaGroup.one := by decide
  have hF : IsBarCycle2 modelGammaGroup (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) :=
    (part3 modelGammaGroup).1 _ hprod
  have hB : IsBarCycle2 modelGammaGroup (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) :=
    (part3 modelGammaGroup).2 _ _ (by decide)
  have eF : evalChain2 modelGammaGroup modelEulerCocycle
      (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) = -1 := by decide
  have sF : evalChain2 modelGammaGroup (pullbackCocycle2 modelSpRep baseMeyerCocycle)
      (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) = 0 := by decide
  have eB : evalChain2 modelGammaGroup modelEulerCocycle
      (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) = 0 := by decide
  have sB : evalChain2 modelGammaGroup (pullbackCocycle2 modelSpRep baseMeyerCocycle)
      (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) = 1 := by decide
  refine ⟨⟨⟨⟨1, 0, 0⟩, 0, 0⟩, ⟨⟨0, 1, 0⟩, 0, 0⟩, by decide⟩, fun _ => rfl, euler_cocycle,
    meyer_cocycle, ⟨by decide, by decide, hprod⟩, hF, hB, eF, sF, eB, sB,
    scaleChain2 (-1) (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs),
    torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB,
    cycle_scale _ _ _ hF, hB, ?_, ?_, eB, sB⟩
  · decide
  · decide

theorem solution' : type_of% @OMA.S_mo_223580.main :=
  ⟨part1, part2, part3, part4, part5, part6⟩

end OMA.S_mo_223580.Pf

theorem OMA.solution : type_of% @OMA.S_mo_223580.main := OMA.S_mo_223580.Pf.solution'
