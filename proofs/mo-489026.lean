import OMAStatements.S_mo_489026
import Mathlib
open OMA.S_mo_489026
private noncomputable def val (s : List (ℝ × M)) (t : ℝ) : M := (s.map (fun p => wave p.1 t • p.2)).sum
private noncomputable def rep : List (ℝ × M × M × M) → List (ℝ × M)
  | [] => [(0,1)]
  | (a,A,B,C)::l => (rep l).map (fun (b,Q) => (-a+b,A*Q)) ++ (rep l).map (fun (b,Q) => (b,B*Q)) ++ (rep l).map (fun (b,Q) => (a+b,C*Q))
private theorem wa (a b t : ℝ) : wave (a+b) t = wave a t * wave b t := by
  simp [wave,add_mul, Complex.exp_add]
private theorem shift (s : List (ℝ × M)) (a t : ℝ) (A : M) : val (s.map (fun (b,Q) => (a+b,A*Q))) t = (wave a t • A) * val s t := by
  induction s with
  | nil => simp [val]
  | cons p s ih => rcases p with ⟨b,Q⟩; simp only [List.map_cons, val,List.sum_cons] at *; rw [ih, mul_add, wa]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; rw [mul_comm (wave b t) (wave a t)]
private theorem repval (l) (t) : val (rep l) t = curve l t := by
  induction l with
  | nil => simp [rep,val,curve,wave]
  | cons p l ih =>
    rcases p with ⟨a,A,B,C⟩
    have hz := shift (rep l) 0 t B
    simp only [zero_add,wave,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at hz
    have va (x y : List (ℝ × M)) : val (x++y) t = val x t + val y t := by simp [val]
    simp only [rep,curve,va,shift,hz,← ih,add_mul]
private theorem repfreq (l) : (rep l).map Prod.fst = freqs (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨a,A,B,C⟩; simp [rep,freqs,← ih,List.map_map,Function.comp_def]
private noncomputable def ev (s : List (ℝ × ℂ)) (t : ℝ) := (s.map (fun p => wave p.1 t * p.2)).sum
private theorem de (s : List (ℝ × ℂ)) (t : ℝ) : HasDerivAt (ev s) (ev (s.map (fun p => (p.1,(p.1 : ℂ)*Complex.I*p.2))) t) t := by
  induction s with
  | nil => change HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 t; exact hasDerivAt_const _ _
  | cons p s ih =>
    have hr := (hasDerivAt_id t).ofReal_comp
    have h := ((hr.const_mul ((p.1 : ℂ)*Complex.I)).cexp.mul_const p.2).add ih
    convert h using 1 <;> first | rfl | simp [ev,wave,Function.comp_def,mul_assoc]
private theorem diff (s : List (ℝ × ℂ)) (a t : ℝ) : deriv (ev s) t - (a : ℂ)*Complex.I*ev s t = ev (s.map (fun p => (p.1,((p.1 : ℂ)-a)*Complex.I*p.2))) t := by
  rw [(de s t).deriv]
  induction s with
  | nil => simp [ev]
  | cons p s ih => simp only [ev,List.map_cons,List.sum_cons] at *; linear_combination ih
private theorem kill (l : List ℝ) (s : List (ℝ × ℂ)) (h : ∀ p ∈ s, p.2 ≠ 0 → p.1 ∈ l) : ode l (ev s) = 0 := by
  induction l generalizing s with
  | nil => funext t; simp only [ode,ev,Pi.zero_apply]; apply List.sum_eq_zero; intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx; have := h p hp; simp_all
  | cons a l ih =>
    simp only [ode,diff]; apply ih; intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; intro hn; have hq' : q.2 ≠ 0 := by intro e; simp [e] at hn
    rcases List.mem_cons.mp (h q hq hq') with e|e
    · simp [e] at hn
    · exact e
private theorem entry (s : List (ℝ × M)) (t i j) : val s t i j = ev (s.map (fun p => (p.1,p.2 i j))) t := by
  induction s with
  | nil => rfl
  | cons p s ih => simpa [val,ev,Matrix.add_apply,Matrix.smul_apply] using congrArg (fun z => wave p.1 t * p.2 i j + z) ih
private theorem annih (l : List (ℝ × M × M × M)) (i j : Fin 3) : ode (freqs (l.map Prod.fst)) (fun t => curve l t i j) = 0 := by

  simp_rw [← repval, entry]
  apply kill
  intro p hp _
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [← repfreq]; exact List.mem_map_of_mem hq
private noncomputable def coeff (p : ℝ × Axis) : ℝ × M × M × M :=
  let P : M := (projection p.2).map Complex.ofReal
  let Q : M := ((1 : RMat) - projection p.2).map Complex.ofReal
  let K : M := (skew p.2).map Complex.ofReal
  (p.1,(1/2 : ℂ) • Q + (Complex.I/2) • K,P,(1/2 : ℂ) • Q - (Complex.I/2) • K)
private theorem equalRot (l : List (ℝ × Axis)) (t : ℝ) : curve (l.map coeff) t = (rotations l t).map Complex.ofReal := by
  induction l with
  | nil => ext i j; simp [curve,rotations,Matrix.one_apply]; split <;> simp_all
  | cons p l ih =>
    rcases p with ⟨a,u⟩
    simp only [List.map_cons,coeff,curve,rotations,ih]
    rw [show ((rot u (a*t) * rotations l t).map Complex.ofReal) = (rot u (a*t)).map Complex.ofReal * (rotations l t).map Complex.ofReal by ext i j; simp [Matrix.mul_apply]]
    congr 1
    ext i j
    simp only [rot,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_sin,Complex.cos,Complex.sin,wave,Complex.ofReal_neg]
    push_cast
    ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_489026.main := by
  intro l i j
  have h := annih (l.map coeff) i j
  simpa only [equalRot,Matrix.map_apply,List.map_map,Function.comp_def,coeff] using h
