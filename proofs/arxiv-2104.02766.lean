import OMAStatements.S_arxiv_2104_02766
import Mathlib

/-! The gauge action of Koppen, Faria Martins and Martin (Lemma 58).
For arbitrary cell-path data, the gauge factors at internal vertices of a
walk cancel. The two edge flatness expressions then transform by the same
group element at the edge source. -/

open OMA.S_arxiv_2104_02766

private theorem transport {V E G : Type} [Group G] {src dst : E → V}
    (g : V → G) (f : E → G) {u v : V} (w : Walk src dst u v) :
    holonomy (fun e => g (src e) * f e * (g (dst e))⁻¹) w =
      g u * holonomy f w * (g v)⁻¹ := by
  induction w with
  | nil => simp [holonomy]
  | forward e p ih =>
    simp only [holonomy,ih]
    group
  | backward e p ih =>
    simp only [holonomy,ih]
    group

private theorem preserve {V E P G X : Type} [Group G] [Group X] [MulDistribMulAction G X]
    (D : CellPaths V E P) (g : V → G) (c : (E → G) × (P → X)) (hc : FullyFlat D c) :
    FullyFlat D (gaugeTransform D g c) := by
  constructor
  · intro p
    change holonomy (fun e => g (D.src e)*c.1 e*(g (D.dst e))⁻¹) (D.boundary p) = 1
    rw [transport,hc.1 p]
    simp
  · intro e
    simp only [gaugeTransform,transport,mul_inv_rev,inv_inv,mul_smul,inv_smul_smul,hc.2 e]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  let act (g : V → G) (c : {c : (E → G) × (P → X) // FullyFlat D c}) :
      {c : (E → G) × (P → X) // FullyFlat D c} :=
    ⟨gaugeTransform D g c.val, preserve D g c.val c.property⟩
  refine ⟨{ smul := act, one_smul := ?_, mul_smul := ?_ },fun _ _ => rfl⟩
  · intro g h c
    change act (g*h) c = act g (act h c)
    apply Subtype.ext
    apply Prod.ext
    · funext e
      simp [act,gaugeTransform, mul_assoc]
    · funext p
      simp [act,gaugeTransform,mul_smul]
  · intro c
    change act 1 c = c
    apply Subtype.ext
    exact Prod.ext (by funext e; simp [act,gaugeTransform]) (by funext p; simp [act,gaugeTransform])
