import OMAStatements.S_arxiv_2301_01117

open Polynomial OMA.S_arxiv_2301_01117

private noncomputable def curve : Form := [⟨1, 4, -27⟩, ⟨4, 4, 256⟩, ⟨4, 1, -27⟩, ⟨7, 1, 256⟩, ⟨6, 0, -27⟩, ⟨9, 0, 256⟩]

private theorem c27 : C (27 : ℂ) = (27 : P) := C_eq_natCast 27
private theorem c256 : C (256 : ℂ) = (256 : P) := C_eq_natCast 256

private theorem curveReduced : reduced 10 curve := by
  refine ⟨![0,1,1], ![1,0,1], ?_⟩
  have h : restrictLine 10 curve (C 0 + X * C 1) (C 1 + X * C 0) (C 1 + X * C 1) =
    (-27) * X^1 + (-135) * X^2 + (-270) * X^3 + (-41) * X^4 + (242) * X^5 + (-68) * X^6 + (-122) * X^7 + (215) * X^8 + (377) * X^9 + (229) * X^10 := by
    norm_num [restrictLine, curve, c27, c256]
    ring
  change transverse 10 (restrictLine 10 curve (C 0 + X * C 1) (C 1 + X * C 0) (C 1 + X * C 1))
  rw [show restrictLine 10 curve _ _ _ = _ from h]
  constructor
  · compute_degree!
  · intro t ht hder
    norm_num [derivative_add, derivative_mul, derivative_pow] at ht hder
    have he : (322399520276229940370508000000000000 : ℂ) = 0 := by
      linear_combination ((167279707148159229931846235228535963) * t^0 + (-9174030447799481077479057167416077) * t^1 + (-264276712958671322769413739060965257) * t^2 + (163556097221941040509026909164625389) * t^3 + (158329366069840091783871787950188889) * t^4 + (-247272040913818060684466579255381569) * t^5 + (-482785633368426487039501483187048233) * t^6 + (-163946274306667328809494384713876943) * t^7 + (125090337667099400330437486309936910) * t^8) * ht + ((-11940722973193701495204000000000000) * t^0 + (-47872477416222214979806235228535963) * t^1 + (9721958065036526072430233310095892) * t^2 + (48833371389554174738359396367805982) * t^3 + (-28782331737170255803457978014355527) * t^4 + (-21278304130626151629494780728897799) * t^5 + (34259984825710418801128982451270019) * t^6 + (51679985180761850502195828984812291) * t^7 + (14335279950295707818740926142180436) * t^8 + (-12509033766709940033043748630993691) * t^9) * hder
    norm_num at he

private theorem curveModular : supersolvable 10 curve := by
  refine ⟨1, by simp, 4, by decide, ?_⟩
  intro a c _
  let s := a*c*(256*a^3 - 27*c^3)
  have hp : restrictLine 10 curve (C a) X (C c) =
      C s * (C c * X^4 + C (a^3*c) * X + C (a^5)) := by
    simp [restrictLine, curve, c27, c256, s, map_add, map_sub, map_mul, map_pow]
    ring
  change _ = 0 ∨ transverse 4 _
  have h01 : (0:Fin 3) ≠ 1 := by decide
  have h02 : (0:Fin 3) ≠ 2 := by decide
  have h12 : (1:Fin 3) ≠ 2 := by decide
  simp only [Matrix.one_apply, h01, h02, h12, Ne.symm h01, Ne.symm h02,
    Ne.symm h12, if_false, if_true, zero_mul,
    one_mul, add_zero, zero_add, map_zero, map_one, mul_zero, mul_one]
  rw [hp]
  by_cases hs : s = 0
  · left
    simp [hs]
  · right
    have ha : a ≠ 0 := fun h => hs (by simp [s,h])
    have hc : c ≠ 0 := fun h => hs (by simp [s,h])
    have hg : 256*a^3 - 27*c^3 ≠ 0 := fun h => hs (by simp [s,h])
    constructor
    · rw [natDegree_C_mul hs]
      compute_degree!
    · intro t ht hd
      simp [derivative_add, derivative_mul, derivative_pow, hs, hc] at ht hd
      have hf : c*t^4+(a^3*c)*t+a^5=0 := by simpa [hs] using ht
      have hd' : 4*t^3+a^3=0 := by
        apply (mul_eq_zero.mp (show c*(4*t^3+a^3)=0 from by linear_combination hd)).resolve_left hc
      have hl : 3*c*t+4*a^2=0 := by
        apply (mul_eq_zero.mp (show a^3*(3*c*t+4*a^2)=0 from by
          linear_combination 4*hf-c*t*hd')).resolve_left (pow_ne_zero _ ha)
      have eq3 := congrArg (fun v : ℂ => v^3) (show 4*a^2 = -(3*c*t) by linear_combination hl)
      apply hg
      apply (mul_eq_zero.mp (show a^3*(256*a^3-27*c^3)=0 from by
        linear_combination 4*eq3-27*c^3*hd')).resolve_left (pow_ne_zero _ ha)

private theorem row0 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 0 0 = 0 := by
  calc
    _ = relation 10 curve A 0 4 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row1 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 0 1 = 0 := by
  calc
    _ = relation 10 curve A 0 5 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row2 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 0 2 = 0 := by
  calc
    _ = relation 10 curve A 0 6 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row3 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 0 3 = 0 := by
  calc
    _ = relation 10 curve A 0 7 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row4 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 0 4 = 0 := by
  calc
    _ = relation 10 curve A 0 8 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row5 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-108 : ℂ) * A 1 0 0 = 0 := by
  calc
    _ = relation 10 curve A 1 3 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row6 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 1 0 + (-108 : ℂ) * A 1 0 1 + (-135 : ℂ) * A 2 0 0 = 0 := by
  calc
    _ = relation 10 curve A 1 4 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row7 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 1 1 + (-108 : ℂ) * A 1 0 2 + (-135 : ℂ) * A 2 0 1 = 0 := by
  calc
    _ = relation 10 curve A 1 5 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row8 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 1 2 + (-108 : ℂ) * A 1 0 3 + (-135 : ℂ) * A 2 0 2 = 0 := by
  calc
    _ = relation 10 curve A 1 6 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row9 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 1 3 + (-108 : ℂ) * A 1 0 4 + (-135 : ℂ) * A 2 0 3 = 0 := by
  calc
    _ = relation 10 curve A 1 7 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row10 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-135 : ℂ) * A 2 0 4 = 0 := by
  calc
    _ = relation 10 curve A 1 8 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row11 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-108 : ℂ) * A 1 1 0 = 0 := by
  calc
    _ = relation 10 curve A 2 3 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row12 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 2 0 + (-108 : ℂ) * A 1 1 1 + (-135 : ℂ) * A 2 1 0 = 0 := by
  calc
    _ = relation 10 curve A 2 4 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row13 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 2 1 + (-108 : ℂ) * A 1 1 2 + (-135 : ℂ) * A 2 1 1 = 0 := by
  calc
    _ = relation 10 curve A 2 5 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row14 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-27 : ℂ) * A 0 2 2 + (-108 : ℂ) * A 1 1 3 + (-135 : ℂ) * A 2 1 2 = 0 := by
  calc
    _ = relation 10 curve A 2 6 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row15 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-135 : ℂ) * A 2 1 3 = 0 := by
  calc
    _ = relation 10 curve A 2 7 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row16 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-108 : ℂ) * A 0 0 2 + (-108 : ℂ) * A 1 2 0 = 0 := by
  calc
    _ = relation 10 curve A 3 3 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row17 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1024 : ℂ) * A 0 0 0 + (-108 : ℂ) * A 0 0 3 + (-27 : ℂ) * A 0 3 0 + (-108 : ℂ) * A 1 2 1 + (-135 : ℂ) * A 2 2 0 = 0 := by
  calc
    _ = relation 10 curve A 3 4 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row18 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1024 : ℂ) * A 0 0 1 + (-108 : ℂ) * A 0 0 4 + (-27 : ℂ) * A 0 3 1 + (-108 : ℂ) * A 1 2 2 + (-135 : ℂ) * A 2 2 1 = 0 := by
  calc
    _ = relation 10 curve A 3 5 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row19 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-108 : ℂ) * A 0 1 2 + (1024 : ℂ) * A 1 0 0 + (-27 : ℂ) * A 1 0 3 + (-108 : ℂ) * A 1 3 0 + (-135 : ℂ) * A 2 0 2 = 0 := by
  calc
    _ = relation 10 curve A 4 3 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row20 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-162 : ℂ) * A 0 0 2 + (-108 : ℂ) * A 0 2 1 + (-27 : ℂ) * A 1 1 2 + (-135 : ℂ) * A 2 1 1 = 0 := by
  calc
    _ = relation 10 curve A 5 2 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row21 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-162 : ℂ) * A 0 0 3 + (-108 : ℂ) * A 0 2 2 + (1024 : ℂ) * A 1 1 0 + (-27 : ℂ) * A 1 1 3 + (-108 : ℂ) * A 1 4 0 + (-135 : ℂ) * A 2 1 2 = 0 := by
  calc
    _ = relation 10 curve A 5 3 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row22 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1024 : ℂ) * A 0 2 1 + (1024 : ℂ) * A 1 1 2 + (512 : ℂ) * A 2 1 1 = 0 := by
  calc
    _ = relation 10 curve A 5 5 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row23 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1024 : ℂ) * A 0 2 2 + (1024 : ℂ) * A 1 1 3 + (512 : ℂ) * A 2 1 2 = 0 := by
  calc
    _ = relation 10 curve A 5 6 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row24 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-162 : ℂ) * A 0 1 0 + (-27 : ℂ) * A 1 2 0 + (-108 : ℂ) * A 2 0 0 = 0 := by
  calc
    _ = relation 10 curve A 6 0 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row25 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1792 : ℂ) * A 0 0 0 + (-162 : ℂ) * A 0 1 1 + (-108 : ℂ) * A 0 3 0 + (-27 : ℂ) * A 1 2 1 + (-108 : ℂ) * A 2 0 1 + (-135 : ℂ) * A 2 2 0 = 0 := by
  calc
    _ = relation 10 curve A 6 1 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row26 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1792 : ℂ) * A 0 0 1 + (-162 : ℂ) * A 0 1 2 + (-108 : ℂ) * A 0 3 1 + (-27 : ℂ) * A 1 2 2 + (-108 : ℂ) * A 2 0 2 + (-135 : ℂ) * A 2 2 1 = 0 := by
  calc
    _ = relation 10 curve A 6 2 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row27 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1792 : ℂ) * A 0 0 2 + (-162 : ℂ) * A 0 1 3 + (1024 : ℂ) * A 1 2 0 + (-108 : ℂ) * A 2 0 3 + (-135 : ℂ) * A 2 2 2 = 0 := by
  calc
    _ = relation 10 curve A 6 3 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row28 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1792 : ℂ) * A 0 0 4 + (1024 : ℂ) * A 0 3 1 + (1024 : ℂ) * A 1 2 2 + (512 : ℂ) * A 2 2 1 = 0 := by
  calc
    _ = relation 10 curve A 6 5 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row29 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (512 : ℂ) * A 2 2 2 = 0 := by
  calc
    _ = relation 10 curve A 6 6 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row30 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (-162 : ℂ) * A 0 2 0 + (256 : ℂ) * A 1 0 0 + (-27 : ℂ) * A 1 3 0 + (-108 : ℂ) * A 2 1 0 = 0 := by
  calc
    _ = relation 10 curve A 7 0 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row31 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (1792 : ℂ) * A 0 1 3 + (1024 : ℂ) * A 0 4 0 + (256 : ℂ) * A 1 0 4 + (1024 : ℂ) * A 1 3 1 + (512 : ℂ) * A 2 0 3 + (512 : ℂ) * A 2 3 0 = 0 := by
  calc
    _ = relation 10 curve A 7 4 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row32 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 0 0 + (-162 : ℂ) * A 0 3 0 + (256 : ℂ) * A 1 1 0 + (-27 : ℂ) * A 1 4 0 + (-108 : ℂ) * A 2 2 0 = 0 := by
  calc
    _ = relation 10 curve A 8 0 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row33 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 1 0 + (-162 : ℂ) * A 0 4 0 + (256 : ℂ) * A 1 2 0 + (256 : ℂ) * A 2 0 0 + (-108 : ℂ) * A 2 3 0 = 0 := by
  calc
    _ = relation 10 curve A 9 0 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row34 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 1 1 + (1792 : ℂ) * A 0 3 0 + (256 : ℂ) * A 1 2 1 + (256 : ℂ) * A 2 0 1 + (512 : ℂ) * A 2 2 0 + (-108 : ℂ) * A 2 3 1 = 0 := by
  calc
    _ = relation 10 curve A 9 1 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row35 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 1 2 + (1792 : ℂ) * A 0 3 1 + (256 : ℂ) * A 1 2 2 + (256 : ℂ) * A 2 0 2 + (512 : ℂ) * A 2 2 1 = 0 := by
  calc
    _ = relation 10 curve A 9 2 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row36 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 1 3 + (256 : ℂ) * A 2 0 3 + (512 : ℂ) * A 2 2 2 = 0 := by
  calc
    _ = relation 10 curve A 9 3 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row37 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 2 0 + (256 : ℂ) * A 1 3 0 + (256 : ℂ) * A 2 1 0 + (-108 : ℂ) * A 2 4 0 = 0 := by
  calc
    _ = relation 10 curve A 10 0 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row38 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 2 1 + (1792 : ℂ) * A 0 4 0 + (256 : ℂ) * A 1 3 1 + (256 : ℂ) * A 2 1 1 + (512 : ℂ) * A 2 3 0 = 0 := by
  calc
    _ = relation 10 curve A 10 1 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row39 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 2 2 + (256 : ℂ) * A 2 1 2 + (512 : ℂ) * A 2 3 1 = 0 := by
  calc
    _ = relation 10 curve A 10 2 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row40 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 3 0 + (256 : ℂ) * A 1 4 0 + (256 : ℂ) * A 2 2 0 = 0 := by
  calc
    _ = relation 10 curve A 11 0 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row41 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 3 1 + (256 : ℂ) * A 2 2 1 + (512 : ℂ) * A 2 4 0 = 0 := by
  calc
    _ = relation 10 curve A 11 1 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row42 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (2304 : ℂ) * A 0 4 0 + (256 : ℂ) * A 2 3 0 = 0 := by
  calc
    _ = relation 10 curve A 12 0 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row43 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (256 : ℂ) * A 2 3 1 = 0 := by
  calc
    _ = relation 10 curve A 12 1 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem row44 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : (256 : ℂ) * A 2 4 0 = 0 := by
  calc
    _ = relation 10 curve A 13 0 := by
      norm_num [relation, curve, shifted, show ∀ r i j, 4 < i+j → A r i j = 0 from hb] <;> ring
    _ = 0 := hr _ _

private theorem coord41 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 2 2 = 0 := by
  linear_combination (1 / 512 : ℂ) * (row29 A hb hr)

private theorem coord43 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 3 1 = 0 := by
  linear_combination (1 / 256 : ℂ) * (row43 A hb hr)

private theorem coord44 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 4 0 = 0 := by
  linear_combination (1 / 256 : ℂ) * (row44 A hb hr)

private theorem coord34 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 0 4 = 0 := by
  linear_combination (-1 / 135 : ℂ) * (row10 A hb hr)

private theorem coord38 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 1 3 = 0 := by
  linear_combination (-1 / 135 : ℂ) * (row15 A hb hr)

private theorem coord15 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 0 0 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row5 A hb hr)

private theorem coord20 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 1 0 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row11 A hb hr)

private theorem coord0 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 0 0 = 0 := by
  linear_combination (-1 / 27 : ℂ) * (row0 A hb hr)

private theorem coord1 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 0 1 = 0 := by
  linear_combination (-1 / 27 : ℂ) * (row1 A hb hr)

private theorem coord2 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 0 2 = 0 := by
  linear_combination (-1 / 27 : ℂ) * (row2 A hb hr)

private theorem coord24 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 2 0 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row16 A hb hr) + -1 * (coord2 A hb hr)

private theorem coord3 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 0 3 = 0 := by
  linear_combination (-1 / 27 : ℂ) * (row3 A hb hr)

private theorem coord4 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 0 4 = 0 := by
  linear_combination (-1 / 27 : ℂ) * (row4 A hb hr)

private theorem coord8 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 1 3 = 0 := by
  linear_combination (1 / 810 : ℂ) * (row27 A hb hr) + (1 / 1920 : ℂ) * (row36 A hb hr) + (-896 / 405 : ℂ) * (coord2 A hb hr) + (-1 / 10 : ℂ) * (coord41 A hb hr) + (-512 / 405 : ℂ) * (coord24 A hb hr)

private theorem coord33 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 0 3 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row27 A hb hr) + (448 / 27 : ℂ) * (coord2 A hb hr) + (-3 / 2 : ℂ) * (coord8 A hb hr) + (-5 / 4 : ℂ) * (coord41 A hb hr) + (256 / 27 : ℂ) * (coord24 A hb hr)

private theorem coord19 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 0 4 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row9 A hb hr) + (-5 / 4 : ℂ) * (coord33 A hb hr) + (-1 / 4 : ℂ) * (coord8 A hb hr)

private theorem coord11 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 2 2 = 0 := by
  linear_combination (1 / 2560 : ℂ) * (row39 A hb hr) + (1 / 7680 : ℂ) * (row23 A hb hr) + (1 / 810 : ℂ) * (row14 A hb hr) + (-1 / 5 : ℂ) * (coord43 A hb hr)

private theorem coord37 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 1 2 = 0 := by
  linear_combination (1 / 256 : ℂ) * (row39 A hb hr) + -2 * (coord43 A hb hr) + -9 * (coord11 A hb hr)

private theorem coord23 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 1 3 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row14 A hb hr) + (-5 / 4 : ℂ) * (coord37 A hb hr) + (-1 / 4 : ℂ) * (coord11 A hb hr)

private theorem coord29 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 4 0 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row21 A hb hr) + (-3 / 2 : ℂ) * (coord3 A hb hr) + -1 * (coord11 A hb hr) + (256 / 27 : ℂ) * (coord20 A hb hr) + (-1 / 4 : ℂ) * (coord23 A hb hr) + (-5 / 4 : ℂ) * (coord37 A hb hr)

private theorem coord12 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 3 0 = 0 := by
  linear_combination (1 / 810 : ℂ) * (row32 A hb hr) + (1 / 1920 : ℂ) * (row40 A hb hr) + (-128 / 45 : ℂ) * (coord0 A hb hr) + (-128 / 405 : ℂ) * (coord20 A hb hr) + (-1 / 10 : ℂ) * (coord29 A hb hr)

private theorem coord39 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 2 0 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row32 A hb hr) + (64 / 3 : ℂ) * (coord0 A hb hr) + (-3 / 2 : ℂ) * (coord12 A hb hr) + (64 / 27 : ℂ) * (coord20 A hb hr) + (-1 / 4 : ℂ) * (coord29 A hb hr)

private theorem coord25 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 2 1 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row17 A hb hr) + (256 / 27 : ℂ) * (coord0 A hb hr) + -1 * (coord3 A hb hr) + (-1 / 4 : ℂ) * (coord12 A hb hr) + (-5 / 4 : ℂ) * (coord39 A hb hr)

private theorem coord6 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 1 1 = 0 := by
  linear_combination (1 / 810 : ℂ) * (row25 A hb hr) + (1 / 1920 : ℂ) * (row34 A hb hr) + (-896 / 405 : ℂ) * (coord0 A hb hr) + (-4 / 5 : ℂ) * (coord12 A hb hr) + (-1 / 10 : ℂ) * (coord25 A hb hr) + (-1 / 10 : ℂ) * (coord39 A hb hr) + (9 / 160 : ℂ) * (coord43 A hb hr)

private theorem coord31 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 0 1 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row25 A hb hr) + (448 / 27 : ℂ) * (coord0 A hb hr) + (-3 / 2 : ℂ) * (coord6 A hb hr) + -1 * (coord12 A hb hr) + (-1 / 4 : ℂ) * (coord25 A hb hr) + (-5 / 4 : ℂ) * (coord39 A hb hr)

private theorem coord17 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 0 2 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row7 A hb hr) + (-1 / 4 : ℂ) * (coord6 A hb hr) + (-5 / 4 : ℂ) * (coord31 A hb hr)

private theorem coord13 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 3 1 = 0 := by
  linear_combination (1 / 2560 : ℂ) * (row41 A hb hr) + (1 / 7680 : ℂ) * (row28 A hb hr) + (1 / 810 : ℂ) * (row18 A hb hr) + (-512 / 405 : ℂ) * (coord1 A hb hr) + (-1 / 10 : ℂ) * (coord4 A hb hr) + (-1 / 5 : ℂ) * (coord44 A hb hr)

private theorem coord40 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 2 1 = 0 := by
  linear_combination (1 / 256 : ℂ) * (row41 A hb hr) + -9 * (coord13 A hb hr) + -2 * (coord44 A hb hr)

private theorem coord26 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 2 2 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row18 A hb hr) + (256 / 27 : ℂ) * (coord1 A hb hr) + -1 * (coord4 A hb hr) + (-1 / 4 : ℂ) * (coord13 A hb hr) + (-5 / 4 : ℂ) * (coord40 A hb hr)

private theorem coord7 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 1 2 = 0 := by
  linear_combination (1 / 810 : ℂ) * (row26 A hb hr) + (1 / 1920 : ℂ) * (row35 A hb hr) + (-896 / 405 : ℂ) * (coord1 A hb hr) + (-4 / 5 : ℂ) * (coord13 A hb hr) + (-1 / 10 : ℂ) * (coord26 A hb hr) + (-1 / 10 : ℂ) * (coord40 A hb hr)

private theorem coord32 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 0 2 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row26 A hb hr) + (448 / 27 : ℂ) * (coord1 A hb hr) + (-3 / 2 : ℂ) * (coord7 A hb hr) + -1 * (coord13 A hb hr) + (-1 / 4 : ℂ) * (coord26 A hb hr) + (-5 / 4 : ℂ) * (coord40 A hb hr)

private theorem coord18 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 0 3 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row8 A hb hr) + (-1 / 4 : ℂ) * (coord7 A hb hr) + (-5 / 4 : ℂ) * (coord32 A hb hr)

private theorem coord27 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 3 0 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row19 A hb hr) + -1 * (coord7 A hb hr) + (256 / 27 : ℂ) * (coord15 A hb hr) + (-1 / 4 : ℂ) * (coord18 A hb hr) + (-5 / 4 : ℂ) * (coord32 A hb hr)

private theorem coord9 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 2 0 = 0 := by
  linear_combination (1 / 810 : ℂ) * (row30 A hb hr) + (1 / 1920 : ℂ) * (row37 A hb hr) + (-128 / 405 : ℂ) * (coord15 A hb hr) + (-1 / 10 : ℂ) * (coord27 A hb hr) + (9 / 160 : ℂ) * (coord44 A hb hr)

private theorem coord35 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 1 0 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row30 A hb hr) + (-3 / 2 : ℂ) * (coord9 A hb hr) + (64 / 27 : ℂ) * (coord15 A hb hr) + (-1 / 4 : ℂ) * (coord27 A hb hr)

private theorem coord21 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 1 1 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row12 A hb hr) + (-1 / 4 : ℂ) * (coord9 A hb hr) + (-5 / 4 : ℂ) * (coord35 A hb hr)

private theorem coord36 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 1 1 = 0 := by
  linear_combination (-1 / 1536 : ℂ) * (row22 A hb hr) + (-2 / 405 : ℂ) * (row13 A hb hr) + (-2 / 405 : ℂ) * (row20 A hb hr) + (-4 / 5 : ℂ) * (coord2 A hb hr)

private theorem coord22 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 1 2 = 0 := by
  linear_combination (-4 / 405 : ℂ) * (row13 A hb hr) + (1 / 405 : ℂ) * (row20 A hb hr) + (2 / 5 : ℂ) * (coord2 A hb hr) + -1 * (coord36 A hb hr)

private theorem coord10 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 2 1 = 0 := by
  linear_combination (-1 / 27 : ℂ) * (row13 A hb hr) + -4 * (coord22 A hb hr) + -5 * (coord36 A hb hr)

private theorem coord14 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 4 0 = 0 := by
  linear_combination (1 / 1280 : ℂ) * (row42 A hb hr) + (-1 / 1920 : ℂ) * (row38 A hb hr) + (1 / 7680 : ℂ) * (row31 A hb hr) + (-7 / 30 : ℂ) * (coord8 A hb hr) + (6 / 5 : ℂ) * (coord10 A hb hr) + (-1 / 30 : ℂ) * (coord19 A hb hr) + (-1 / 15 : ℂ) * (coord33 A hb hr) + (2 / 15 : ℂ) * (coord36 A hb hr)

private theorem coord42 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 3 0 = 0 := by
  linear_combination (1 / 256 : ℂ) * (row42 A hb hr) + -9 * (coord14 A hb hr)

private theorem coord28 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 3 1 = 0 := by
  linear_combination (1 / 1024 : ℂ) * (row31 A hb hr) + (-7 / 4 : ℂ) * (coord8 A hb hr) + -1 * (coord14 A hb hr) + (-1 / 4 : ℂ) * (coord19 A hb hr) + (-1 / 2 : ℂ) * (coord33 A hb hr) + (-1 / 2 : ℂ) * (coord42 A hb hr)

private theorem coord5 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 0 1 0 = 0 := by
  linear_combination (1 / 810 : ℂ) * (row24 A hb hr) + (1 / 1920 : ℂ) * (row33 A hb hr) + (27 / 320 : ℂ) * (coord14 A hb hr) + (-1 / 10 : ℂ) * (coord24 A hb hr) + (9 / 160 : ℂ) * (coord42 A hb hr)

private theorem coord30 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 2 0 0 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row24 A hb hr) + (-3 / 2 : ℂ) * (coord5 A hb hr) + (-1 / 4 : ℂ) * (coord24 A hb hr)

private theorem coord16 (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : A 1 0 1 = 0 := by
  linear_combination (-1 / 108 : ℂ) * (row6 A hb hr) + (-1 / 4 : ℂ) * (coord5 A hb hr) + (-5 / 4 : ℂ) * (coord30 A hb hr)

private theorem noSmall (A : Triple) (hb : bounded 4 A) (hr : ∀ i j, relation 10 curve A i j = 0) : ∀ r i j, A r i j = 0 := by
  have z0 := coord0 A hb hr
  have z1 := coord1 A hb hr
  have z2 := coord2 A hb hr
  have z3 := coord3 A hb hr
  have z4 := coord4 A hb hr
  have z5 := coord5 A hb hr
  have z6 := coord6 A hb hr
  have z7 := coord7 A hb hr
  have z8 := coord8 A hb hr
  have z9 := coord9 A hb hr
  have z10 := coord10 A hb hr
  have z11 := coord11 A hb hr
  have z12 := coord12 A hb hr
  have z13 := coord13 A hb hr
  have z14 := coord14 A hb hr
  have z15 := coord15 A hb hr
  have z16 := coord16 A hb hr
  have z17 := coord17 A hb hr
  have z18 := coord18 A hb hr
  have z19 := coord19 A hb hr
  have z20 := coord20 A hb hr
  have z21 := coord21 A hb hr
  have z22 := coord22 A hb hr
  have z23 := coord23 A hb hr
  have z24 := coord24 A hb hr
  have z25 := coord25 A hb hr
  have z26 := coord26 A hb hr
  have z27 := coord27 A hb hr
  have z28 := coord28 A hb hr
  have z29 := coord29 A hb hr
  have z30 := coord30 A hb hr
  have z31 := coord31 A hb hr
  have z32 := coord32 A hb hr
  have z33 := coord33 A hb hr
  have z34 := coord34 A hb hr
  have z35 := coord35 A hb hr
  have z36 := coord36 A hb hr
  have z37 := coord37 A hb hr
  have z38 := coord38 A hb hr
  have z39 := coord39 A hb hr
  have z40 := coord40 A hb hr
  have z41 := coord41 A hb hr
  have z42 := coord42 A hb hr
  have z43 := coord43 A hb hr
  have z44 := coord44 A hb hr
  intro r i j
  by_cases h : 4 < i+j
  · exact hb r i j h
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    fin_cases r <;> interval_cases i <;> interval_cases j <;> first | assumption | omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2301_01117.main) := by
  intro h
  obtain ⟨e,g,hs,A,B,hA,hB,rA,rB,x,y,r,s,hn⟩ :=
    h 10 (by decide) curve (by simp [curve] <;> decide) curveReduced curveModular
  rcases le_or_gt e 4 with he | he
  · have hz := noSmall A (fun r i j hij => hA r i j (by omega)) rA
    simp [component, hz] at hn
  · have hz := noSmall B (fun r i j hij => hB r i j (by omega)) rB
    simp [component, hz] at hn
