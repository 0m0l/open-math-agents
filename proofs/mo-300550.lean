import OMAStatements.S_mo_300550

open OMA.S_mo_300550

namespace OMA.P_mo_300550

lemma s33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
lemma s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma qinj : Function.Injective qValue := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (a : ℝ) + (b : ℝ) * Real.sqrt 33 = (c : ℝ) + (d : ℝ) * Real.sqrt 33 at h
  have irr : Irrational (Real.sqrt 33) := by
    rw [irrational_sqrt_ofNat_iff]
    decide +kernel
  by_cases e : b = d
  · subst d
    have : (a : ℝ) = (c : ℝ) := by linarith
    exact Prod.ext (by exact_mod_cast this) rfl
  · exfalso
    apply irr
    refine ⟨(c-a)/(b-d), ?_⟩
    push_cast
    have ne : (b : ℝ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
    apply (div_eq_iff ne).2
    linarith

lemma pinj : Function.Injective plane := by
  intro a b h
  apply Prod.ext (qinj (congrArg Prod.fst h))
  apply qinj
  have hh := congrArg Prod.snd h
  change Real.sqrt 3 * qValue a.2 = Real.sqrt 3 * qValue b.2 at hh
  exact mul_left_cancel₀ (by positivity : Real.sqrt 3 ≠ 0) hh

lemma pmul (u v : Point) : plane (mul u v) = complexProduct (plane u) (plane v) := by
  apply Prod.ext <;>
    simp [plane, mul, complexProduct, qValue, qAdd, qSub, qMul, Rat.cast_add, Rat.cast_mul, Rat.cast_sub] <;>
    ring_nf <;> simp [s33,s3] <;> ring

lemma psub (u v : Point) : plane (sub u v) = difference (plane u) (plane v) := by
  apply Prod.ext <;> simp [plane, sub, qValue, qSub, difference] <;> ring

lemma punit (u : Point) : unit (plane u) ↔ normSq u = (1,0) := by
  have h : qValue (normSq u) = (plane u).1 ^ 2 + (plane u).2 ^ 2 := by
    simp [qValue, normSq, qAdd, qMul, plane]
    ring_nf
    simp [s33, s3] <;> ring
  change _ = 1 ↔ _
  rw [← h]
  have h1 : qValue (1,0) = 1 := by norm_num [qValue]
  rw [← h1, qinj.eq_iff]

lemma memedge (l : List Point) (t : Plane) :
    t ∈ directions (l.map plane) ↔ t ∈ (edgeVectors l).map plane := by
  simp only [directions, Set.mem_setOf_eq, edgeVectors, List.mem_map, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl, h⟩
    exact ⟨sub v u, ⟨u, hu, ⟨v,hv,rfl⟩, (punit _).1 (by rwa [psub])⟩, psub _ _⟩
  · rintro ⟨_, ⟨u, hu, ⟨v,hv,rfl⟩, h⟩, rfl⟩
    exact ⟨plane u, ⟨u,hu,rfl⟩, plane v, ⟨v,hv,rfl⟩, psub _ _, (punit _).2 h⟩

lemma mapsubset {l r : List Point} (h : l ⊆ r) : l.map plane ⊆ r.map plane := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact List.mem_map.mpr ⟨u,h hu,rfl⟩

def rotU (i : Fin 6) : List Point := U.map (mul (hexPow i.val))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma uedges : edgeVectors U ⊆ threeClasses ∧ threeClasses ⊆ edgeVectors U := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma tedges : edgeVectors tightSpindles ⊆ fiveClasses ∧ fiveClasses ⊆ edgeVectors tightSpindles := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma vedges : edgeVectors V ⊆ fiveClasses ∧ fiveClasses ⊆ edgeVectors V := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma redges (i : Fin 6) : edgeVectors (rotU i) ⊆ threeClasses ∧ threeClasses ⊆ edgeVectors (rotU i) := by
  fin_cases i <;> decide +kernel

lemma place_eq (p : Placement) : placedU p = (rotU p.2).map (OMA.S_mo_300550.translate p.1 ∘ plane) := by
  simp [placedU, rotU, List.map_map, Function.comp_def, pmul]

lemma trans_diff (p u v : Plane) : difference (OMA.S_mo_300550.translate p v) (OMA.S_mo_300550.translate p u) = difference v u := by
  apply Prod.ext <;> simp [OMA.S_mo_300550.translate, difference] <;> ring

lemma place_dirs (p : Placement) (t : Plane) : t ∈ directions (placedU p) ↔ t ∈ threeClasses.map plane := by
  rw [place_eq, ← List.map_map (f := plane) (g := OMA.S_mo_300550.translate p.1)]
  have e : t ∈ directions (((rotU p.2).map plane).map (OMA.S_mo_300550.translate p.1)) ↔ t ∈ directions ((rotU p.2).map plane) := by
    simp only [directions, Set.mem_setOf_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h, ht⟩
      exact ⟨u,hu,v,hv, h.trans (trans_diff _ _ _),ht⟩
    · rintro ⟨u, hu, v, hv, h, ht⟩
      exact ⟨OMA.S_mo_300550.translate p.1 u,⟨u,hu,rfl⟩,OMA.S_mo_300550.translate p.1 v,⟨v,hv,rfl⟩,h.trans (trans_diff _ _ _).symm,ht⟩
  rw [e, memedge]
  exact ⟨fun h => mapsubset (redges p.2).1 h, fun h => mapsubset (redges p.2).2 h⟩

def latticeRep (u : Point) : Point :=
  latticePoint (12*u.1.1).num (12*u.1.2).num (12*u.2.1).num (12*u.2.2).num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma rot_lattice (i : Fin 6) : ∀ u ∈ rotU i, latticeRep u = u := by
  fin_cases i <;> decide +kernel

lemma placed_rep {p : Placement} {w : Plane} (h : w ∈ placedU p) :
    ∃ a b c d : ℤ, w = OMA.S_mo_300550.translate p.1 (plane (latticePoint a b c d)) := by
  rw [place_eq] at h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  refine ⟨(12*u.1.1).num,(12*u.1.2).num,(12*u.2.1).num,(12*u.2.2).num,?_⟩
  change _ = OMA.S_mo_300550.translate _ (plane (latticeRep u))
  rw [rot_lattice _ u hu]
  rfl

lemma lat_sub (a b c d e f g h : ℤ) :
    sub (latticePoint a b c d) (latticePoint e f g h) =
    latticePoint (a-e) (b-f) (c-g) (d-h) := by
  apply Prod.ext <;> apply Prod.ext <;> simp [latticePoint, sub, qSub] <;> ring

lemma lat_trans {base p w : Plane} (hp : onLattice base p)
    (hw : ∃ a b c d : ℤ, w = OMA.S_mo_300550.translate p (plane (latticePoint a b c d))) : onLattice base w := by
  obtain ⟨a,b,c,d,ha⟩ := hp
  obtain ⟨e,f,g,h,rfl⟩ := hw
  refine ⟨a+e,b+f,c+g,d+h,?_⟩
  have h1 := congrArg Prod.fst ha
  have h2 := congrArg Prod.snd ha
  simp [difference, plane, qValue, latticePoint] at h1 h2
  apply Prod.ext <;> simp [difference, OMA.S_mo_300550.translate, plane, qValue, latticePoint] <;> linarith

lemma lat_back {base p w : Plane} (hw : onLattice base w)
    (hp : ∃ a b c d : ℤ, w = OMA.S_mo_300550.translate p (plane (latticePoint a b c d))) : onLattice base p := by
  obtain ⟨a,b,c,d,ha⟩ := hw
  obtain ⟨e,f,g,h,rfl⟩ := hp
  refine ⟨a-e,b-f,c-g,d-h,?_⟩
  have h1 := congrArg Prod.fst ha
  have h2 := congrArg Prod.snd ha
  simp [difference, OMA.S_mo_300550.translate, plane, qValue, latticePoint] at h1 h2
  apply Prod.ext <;> simp [difference, plane, qValue, latticePoint] <;> linarith

lemma lat_diff {base u v : Plane} (hu : onLattice base u) (hv : onLattice base v) :
    ∃ a b c d : ℤ, difference v u = plane (latticePoint a b c d) := by
  obtain ⟨a,b,c,d,ha⟩ := hv
  obtain ⟨e,f,g,h,hb⟩ := hu
  refine ⟨a-e,b-f,c-g,d-h,?_⟩
  rw [← lat_sub, psub, ← ha, ← hb]
  apply Prod.ext <;> simp [difference] <;> ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma finite_lat :
    ∀ (a : Fin 25) (b : Fin 5) (c : Fin 13) (d : Fin 3),
    let A := (a.val : ℤ)-12
    let B := (b.val : ℤ)-2
    let C := (c.val : ℤ)-6
    let D := (d.val : ℤ)-1
    A^2+33*B^2+3*C^2+99*D^2=144 →
    A*B+3*C*D=0 → latticePoint A B C D ∈ threeClasses := by decide +kernel

lemma lat_unit (a b c d : ℤ) (h : unit (plane (latticePoint a b c d))) :
    latticePoint a b c d ∈ threeClasses := by
  have h' := (punit _).1 h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  simp [normSq, qAdd, qMul, latticePoint] at h1 h2
  have e1 : a^2+33*b^2+3*c^2+99*d^2=144 := by
    have hh : (a : ℚ)^2+33*(b : ℚ)^2+3*(c : ℚ)^2+99*(d : ℚ)^2=144 := by nlinarith
    exact_mod_cast hh
  have e2 : a*b+3*c*d=0 := by
    have hh : (a : ℚ)*(b : ℚ)+3*(c : ℚ)*(d : ℚ)=0 := by nlinarith
    exact_mod_cast hh
  have ha : -12 ≤ a ∧ a ≤ 12 := by
    constructor <;> by_contra! hh
    · have hh' : a ≤ -13 := by omega
      nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d, mul_nonneg (by linarith : 0 ≤ -a-13) (by linarith : 0 ≤ -a+13)]
    · have hh' : 13 ≤ a := by omega
      nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d, mul_nonneg (by linarith : 0 ≤ a-13) (by linarith : 0 ≤ a+13)]
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    constructor <;> by_contra! hh
    · have hh' : b ≤ -3 := by omega
      nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d, mul_nonneg (by linarith : 0 ≤ -b-3) (by linarith : 0 ≤ -b+3)]
    · have hh' : 3 ≤ b := by omega
      nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d, mul_nonneg (by linarith : 0 ≤ b-3) (by linarith : 0 ≤ b+3)]
  have hc : -6 ≤ c ∧ c ≤ 6 := by
    constructor <;> by_contra! hh
    · have hh' : c ≤ -7 := by omega
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, mul_nonneg (by linarith : 0 ≤ -c-7) (by linarith : 0 ≤ -c+7)]
    · have hh' : 7 ≤ c := by omega
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, mul_nonneg (by linarith : 0 ≤ c-7) (by linarith : 0 ≤ c+7)]
  have hd : -1 ≤ d ∧ d ≤ 1 := by
    constructor <;> by_contra! hh
    · have hh' : d ≤ -2 := by omega
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, mul_nonneg (by linarith : 0 ≤ -d-2) (by linarith : 0 ≤ -d+2)]
    · have hh' : 2 ≤ d := by omega
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, mul_nonneg (by linarith : 0 ≤ d-2) (by linarith : 0 ≤ d+2)]
  let A : Fin 25 := ⟨(a+12).toNat, by omega⟩
  let B : Fin 5 := ⟨(b+2).toNat, by omega⟩
  let C : Fin 13 := ⟨(c+6).toNat, by omega⟩
  let D : Fin 3 := ⟨(d+1).toNat, by omega⟩
  have hA : (A.val : ℤ)-12 = a := by dsimp [A]; omega
  have hB : (B.val : ℤ)-2 = b := by dsimp [B]; omega
  have hC : (C.val : ℤ)-6 = c := by dsimp [C]; omega
  have hD : (D.val : ℤ)-1 = d := by dsimp [D]; omega
  have H := finite_lat A B C D
  dsimp only at H
  rw [hA,hB,hC,hD] at H
  exact H e1 e2

lemma combined_dirs (base : Plane) (copies : List Placement) (hne : copies ≠ [])
    (hl : ∀ p ∈ copies, onLattice base p.1) (t : Plane) :
    t ∈ directions (combinedVertices copies) ↔ t ∈ threeClasses.map plane := by
  constructor
  · rintro ⟨u,hu,v,hv,rfl,ht⟩
    obtain ⟨p,hp,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨q,hq,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨a,b,c,d,h⟩ := lat_diff (lat_trans (hl p hp) (placed_rep hu)) (lat_trans (hl q hq) (placed_rep hv))
    exact List.mem_map.mpr ⟨_, lat_unit a b c d (h ▸ ht),h.symm⟩
  · intro ht
    cases copies with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨u,hu,v,hv,h,ht⟩ := (place_dirs p t).2 ht
      exact ⟨u,List.mem_flatMap.mpr ⟨p,by simp,hu⟩,v,List.mem_flatMap.mpr ⟨p,by simp,hv⟩,h,ht⟩

lemma assembly (copies : List Placement) (h : OverlapAssembly copies) :
    copies ≠ [] ∧ ∃ base : Plane, ∀ p ∈ copies, onLattice base p.1 := by
  induction h with
  | single p =>
    refine ⟨by simp,p.1,?_⟩
    intro q hq
    simp at hq
    subst q
    exact ⟨0,0,0,0,by apply Prod.ext <;> norm_num [difference, plane,qValue,latticePoint]⟩
  | @attach copies q built shared ih =>
    obtain ⟨_,base,hb⟩ := ih
    obtain ⟨p,hp,w,hw,hq⟩ := shared
    refine ⟨by simp,base,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact lat_back (lat_trans (hb p hp) (placed_rep hw)) (placed_rep hq)
    · exact hb r hr

lemma radd (a b : ℝ) : rotationVector (a+b) = complexProduct (rotationVector a) (rotationVector b) := by
  simp [rotationVector,complexProduct,Real.cos_add,Real.sin_add]
  ring

lemma phex : plane hex = rotationVector (Real.pi / 3) := by
  simp [plane,hex,qValue,rotationVector,Real.cos_pi_div_three,Real.sin_pi_div_three]
  constructor <;> ring

lemma ptilt : plane tilt = rotationVector tiltAngle := by
  have h : Real.sqrt 3 / 6 ≤ 1 := by nlinarith [s3, Real.sqrt_nonneg 3]
  have h' : -1 ≤ Real.sqrt 3 / 6 := by linarith [Real.sqrt_nonneg 3]
  have hs := Real.sin_arcsin h' h
  have hc := Real.cos_arcsin_nonneg (Real.sqrt 3 / 6)
  have he := Real.sin_sq_add_cos_sq (Real.arcsin (Real.sqrt 3 / 6))
  rw [hs] at he
  have hc' : Real.cos (Real.arcsin (Real.sqrt 3 / 6)) = Real.sqrt 33 / 6 := by
    have hh : Real.cos (Real.arcsin (Real.sqrt 3 / 6)) ^ 2 = (Real.sqrt 33 / 6)^2 := by nlinarith [s3,s33]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right (by
      intro H
      have hp : 0 < Real.sqrt 33 / 6 := by positivity
      linarith)
  simp [plane,tilt,qValue,rotationVector,tiltAngle,hs,hc']
  constructor <;> ring

lemma pinv : plane tiltInv = rotationVector (-tiltAngle) := by
  have h1 := congrArg Prod.fst ptilt
  have h2 := congrArg Prod.snd ptilt
  simp [plane,tilt,qValue,rotationVector] at h1 h2
  apply Prod.ext <;> simp [plane,tiltInv,qValue,rotationVector,Real.cos_neg,Real.sin_neg] <;> linarith

lemma hp (n : ℕ) : plane (hexPow n) = rotationVector ((n : ℝ) * (Real.pi / 3)) := by
  induction n with
  | zero => simp [hexPow,one,plane,qValue,rotationVector]
  | succ n ih =>
    rw [hexPow,pmul,phex,ih,← radd]
    congr 1
    push_cast
    ring

lemma orb_mem (r : Point) (a : ℝ) (hr : plane r = rotationVector a) (t : Plane) :
    t ∈ (orbit r).map plane ↔ ∃ i : Fin 6, t = rotationVector ((i.val : ℝ) * (Real.pi/3)+a) := by
  simp only [orbit,List.map_map,List.mem_map,List.mem_range,Function.comp_apply,pmul,hp,hr,← radd]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,rfl⟩

lemma angles (t : Plane) : t ∈ fiveClasses.map plane ↔ ∃ (i : Fin 6) (j : ℤ), -2 ≤ j ∧ j ≤ 2 ∧
      t = rotationVector ((i.val : ℝ) * (Real.pi / 3) + (j : ℝ) * tiltAngle) := by
  have h0 : plane one = rotationVector (0*tiltAngle) := by simp [plane,one,qValue,rotationVector]
  have hm1 : plane tiltInv = rotationVector ((-1:ℝ)*tiltAngle) := by simpa using pinv
  have h1 : plane tilt = rotationVector (1*tiltAngle) := by simpa using ptilt
  have hm2 : plane (mul tiltInv tiltInv) = rotationVector ((-2:ℝ)*tiltAngle) := by
    rw [pmul,pinv,← radd]; congr 1; ring
  have h2 : plane (mul tilt tilt) = rotationVector (2*tiltAngle) := by
    rw [pmul,ptilt,← radd]; congr 1; ring
  simp only [fiveClasses,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_nil,List.mem_append,List.not_mem_nil,or_false,
    orb_mem _ _ hm2, orb_mem _ _ hm1,orb_mem _ _ h0,orb_mem _ _ h1,orb_mem _ _ h2]
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨i,-2,by omega,by omega,by simpa using hi⟩
    · exact ⟨i,-1,by omega,by omega,by simpa using hi⟩
    · exact ⟨i,0,by omega,by omega,by simpa using hi⟩
    · exact ⟨i,1,by omega,by omega,by simpa using hi⟩
    · exact ⟨i,2,by omega,by omega,by simpa using hi⟩
  · rintro ⟨i,j,hj,hj',h⟩
    interval_cases j <;> norm_num at h ⊢
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr (Or.inl ⟨i,h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i,h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,h⟩)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma shared :
    ((turnedSpindle tiltInv).filter (fun x => decide (x ∈ turnedSpindle tilt))) ⊆ sharedRhombus ∧
    sharedRhombus ⊆ ((turnedSpindle tiltInv).filter (fun x => decide (x ∈ turnedSpindle tilt))) := by decide +kernel

lemma sh (t : Plane) : t ∈ (turnedSpindle tiltInv).map plane ∧ t ∈ (turnedSpindle tilt).map plane ↔ t ∈ sharedRhombus.map plane := by
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hb
    have h := pinj he
    subst v
    exact List.mem_map.mpr ⟨u,shared.1 (List.mem_filter.mpr ⟨hu,decide_eq_true hv⟩),rfl⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have hh := List.mem_filter.mp (shared.2 hu)
    exact ⟨List.mem_map.mpr ⟨u,hh.1,rfl⟩, List.mem_map.mpr ⟨u,of_decide_eq_true hh.2,rfl⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma vnorm : ∀ u ∈ V, normSq (sub u origin) = (1,0) ↔ u ∈ fiveClasses := by decide +kernel

end OMA.P_mo_300550

open OMA.P_mo_300550

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_300550.main := by
  refine ⟨pmul,phex,ptilt,pinv,by decide +kernel,?_,(List.nodup_map_iff pinj).2 (by decide +kernel),by decide +kernel,
    place_dirs,?_,?_,?_,combined_dirs,?_,sh,?_,(List.nodup_map_iff pinj).2 (by decide +kernel),by decide +kernel,?_,angles,?_⟩
  · intro t
    rw [memedge]
    exact ⟨fun h => mapsubset uedges.1 h, fun h => mapsubset uedges.2 h⟩
  · intro copies hn t
    constructor
    · rintro ⟨p,_,hp⟩
      exact (place_dirs p t).1 hp
    · intro ht
      cases copies with
      | nil => contradiction
      | cons p ps => exact ⟨p,by simp,(place_dirs p t).2 ht⟩
  · intro base p hp w hw
    exact lat_trans hp (placed_rep hw)
  · intro base p q w hp hw hq
    exact lat_back (lat_trans hp (placed_rep hw)) (placed_rep hq)
  · intro copies hc t
    obtain ⟨hne,base,hl⟩ := assembly _ hc
    exact combined_dirs base copies hne hl t
  · intro t
    rw [memedge]
    exact ⟨fun h => mapsubset tedges.1 h, fun h => mapsubset tedges.2 h⟩
  · intro t
    rw [memedge]
    exact ⟨fun h => mapsubset vedges.1 h, fun h => mapsubset vedges.2 h⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    rw [← psub, punit, vnorm u hu]
    simp only [List.mem_map]
    exact ⟨fun h => ⟨u,h,rfl⟩, fun ⟨v,h,hv⟩ => pinj hv ▸ h⟩
