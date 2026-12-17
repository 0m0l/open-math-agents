import OMAStatements.S_mo_458602

namespace OMA.CayleyFast
open OMA.S_mo_458602
noncomputable section

def re : (n : ℕ) → Level n → ℝ
  | 0, x => x
  | n+1, x => re n x.1

def scalar : (n : ℕ) → ℝ → Level n
  | 0, x => x
  | n+1, x => (scalar n x, 0)

def dot : (n : ℕ) → Level n → Level n → ℝ
  | 0, x, y => (x : ℝ) * (y : ℝ)
  | n+1, x, y => dot n x.1 y.1 + dot n x.2 y.2

theorem scalar_add (n) (x y : ℝ) :
    scalar n (x+y) = scalar n x + scalar n y := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext ih (zero_add _).symm

theorem conj_add (n) (x y : Level n) : conj n (x+y) = conj n x + conj n y := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih _ _) (neg_add _ _)

theorem conj_formula (n) (x : Level n) :
    conj n x = scalar n (2 * re n x) - x := by
  induction n with
  | zero => change (x : ℝ) = 2*(x : ℝ)-(x : ℝ); ring
  | succ n ih => exact Prod.ext (ih _) (zero_sub _).symm

theorem bilinear (n) :
    (∀ x y z : Level n, product n (x+y) z = product n x z + product n y z) ∧
    (∀ x y z : Level n, product n x (y+z) = product n x y + product n x z) := by
  induction n with
  | zero => exact ⟨fun x y z => add_mul (x : ℝ) y z, fun x y z => mul_add (x : ℝ) y z⟩
  | succ n ih =>
    constructor <;> intro x y z <;> apply Prod.ext
    all_goals simp only [product, Prod.fst_add, Prod.snd_add, conj_add, ih.1, ih.2]
    all_goals abel

theorem prod_scalar (n) (r : ℝ) :
    ∀ x : Level n, product n (scalar n r) x = r • x ∧ product n x (scalar n r) = r • x := by
  induction n with
  | zero => intro x; exact ⟨rfl, mul_comm (x : ℝ) r⟩
  | succ n ih =>
    intro x
    have hzero (z : Level n) : product n 0 z = 0 ∧ product n z 0 = 0 := by
      have h := (bilinear n).1 0 0 z
      have h' := (bilinear n).2 z 0 0
      simp only [add_zero] at h h'
      exact ⟨(add_eq_left.mp h.symm), (add_eq_left.mp h'.symm)⟩
    have hc : conj n (scalar n r) = scalar n r := by
      clear ih x hzero
      induction n with
      | zero => rfl
      | succ n ih => exact Prod.ext ih (neg_zero)
    have cz : conj n 0 = 0 := by
      have h := conj_add n 0 0
      simpa only [add_zero, add_eq_left] using h.symm
    obtain ⟨a,b⟩ := x
    constructor <;> apply Prod.ext
    all_goals simp [product, scalar, hc, (ih _).1, (ih _).2, (hzero _).1, (hzero _).2, cz]


def mulL (n) (x : Level n) : Level n →+ Level n :=
  AddMonoidHom.mk' (product n x) ((bilinear n).2 x)

def mulR (n) (y : Level n) : Level n →+ Level n :=
  AddMonoidHom.mk' (fun x => product n x y) (fun x z => (bilinear n).1 x z y)

theorem conj_conj (n) (x : Level n) : conj n (conj n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih _) (neg_neg _)

theorem norm_id (n) (x : Level n) :
    product n (conj n x) x = scalar n (dot n x x) ∧
    product n x (conj n x) = scalar n (dot n x x) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := x
    have hn (u v : Level n) : product n u (-v) = -product n u v := (mulL n u).map_neg v
    have hn' (u v : Level n) : product n (-u) v = -product n u v := (mulR n v).map_neg u
    have hc : conj n (-b) = -conj n b :=
      (AddMonoidHom.mk' (conj n) (conj_add n)).map_neg b
    constructor <;> apply Prod.ext
    all_goals simp [product, conj, dot, scalar_add, scalar, hn, hn', hc, conj_conj, (ih _).1, (ih _).2]

theorem dot_cross (n) (x y : Level n) :
    dot n (x+y) (x+y) = dot n x x + dot n y y + 2*dot n x y := by
  induction n with
  | zero => change ((x : ℝ)+y)*((x : ℝ)+y) = _; simp [dot]; ring
  | succ n ih =>
    simp only [dot, Prod.fst_add, Prod.snd_add, ih]
    ring

theorem dot_comm (n) (x y : Level n) : dot n x y = dot n y x := by
  induction n with
  | zero => exact mul_comm (x : ℝ) _
  | succ n ih => exact congrArg₂ (·+·) (ih _ _) (ih _ _)

theorem mixed (n) (x y : Level n) :
    product n (conj n x) y + product n (conj n y) x = scalar n (2*dot n x y) := by
  have h := (norm_id n (x+y)).1
  rw [conj_add, (bilinear n).1, (bilinear n).2, (bilinear n).2,
    (norm_id n x).1, (norm_id n y).1, dot_cross, scalar_add, scalar_add] at h
  exact add_left_cancel (a := scalar n (dot n x x) + scalar n (dot n y y))
    (by convert h using 1; abel)

theorem swap_sum (n) (x y : Level n) :
    product n x y + product n y x =
      (2*re n x) • y + (2*re n y) • x - scalar n (2*dot n x y) := by
  have h := mixed n x y
  have hsub (a b c : Level n) : product n (a-b) c = product n a c - product n b c :=
    (mulR n c).map_sub a b
  rw [conj_formula, conj_formula, hsub, hsub, (prod_scalar n _ _).1, (prod_scalar n _ _).1] at h
  rw [← h]
  abel

def merge (n) (a b c d p q r : Level n) : Level (n+1) :=
  (p-q + (2*re n b) • d - scalar n (2*dot n b d),
   p+q-r + ((2*re n d) • a + (2*re n a) • d + (2*re n c) • b) - scalar n (2*dot n a d))

theorem merge_correct (n) (a b c d : Level n) :
    merge n a b c d (product n a c) (product n b d) (product n (a+b) (c+d)) =
      product (n+1) (a,b) (c,d) := by
  have hl (x y : Level n) : product n (conj n x) y = (2*re n x) • y - product n x y := by
    rw [conj_formula]
    exact ((mulR n y).map_sub _ _).trans (congrArg (· - product n x y) (prod_scalar n _ y).1)
  have hr (x y : Level n) : product n x (conj n y) = (2*re n y) • x - product n x y := by
    rw [conj_formula]
    exact ((mulL n x).map_sub _ _).trans (congrArg (· - product n x y) (prod_scalar n _ x).2)
  have swap (x y : Level n) : product n y x =
      (2*re n x) • y + (2*re n y) • x - scalar n (2*dot n x y) - product n x y := by
    rw [← swap_sum]
    abel
  apply Prod.ext
  · simp only [merge, product, hl, swap b d]
    abel
  · simp only [merge, product, hr, (bilinear n).1, (bilinear n).2, swap a d]
    abel

def Within {A B : Type} (k : ℕ) (f : A → B) : Prop :=
  ∃ j ≤ k, Circuit j f

namespace Within

variable {A B C D : Type} {i j k m : ℕ}

theorem ofCircuit {f : A → B} (h : Circuit i f) : Within i f :=
  ⟨i, le_rfl, h⟩

theorem weaken {f : A → B} (h : Within i f) (hij : i ≤ j) : Within j f := by
  obtain ⟨a,ha,hf⟩ := h
  exact ⟨a,ha.trans hij,hf⟩

theorem pair {f : A → B} {g : A → C} (hf : Within i f) (hg : Within j g) :
    Within (i+j) (fun x => (f x,g x)) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a+b, Nat.add_le_add ha hb, hf.pair hg⟩

theorem seq {f : A → B} {g : B → C} (hf : Within i f) (hg : Within j g) :
    Within (i+j) (fun x => g (f x)) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a+b, Nat.add_le_add ha hb, hf.seq hg⟩

theorem app₂ {f : A → B} {g : A → C} {op : B × C → D} (hop : Within k op)
    (hf : Within i f) (hg : Within j g) :
    Within (i+j+k) (fun x => op (f x,g x)) := (hf.pair hg).seq hop

theorem fst {f : A → B × C} (h : Within i f) : Within i (fun x => (f x).1) :=
  (h.seq (ofCircuit Circuit.left)).weaken (by omega)

theorem snd {f : A → B × C} (h : Within i f) : Within i (fun x => (f x).2) :=
  (h.seq (ofCircuit Circuit.right)).weaken (by omega)

end Within

open Within

theorem reCircuit (n) : Within 0 (re n) := by
  induction n with
  | zero => exact ofCircuit Circuit.wire
  | succ n ih => exact (ofCircuit Circuit.left).seq ih

theorem zeroCircuit (A : Type) (n) : Within 0 (fun _ : A => (0 : Level n)) := by
  induction n with
  | zero => exact ofCircuit (Circuit.const 0)
  | succ n ih => exact ih.pair ih

theorem scalarCircuit (n) : Within 0 (scalar n) := by
  induction n with
  | zero => exact ofCircuit Circuit.wire
  | succ n ih => exact ih.pair (zeroCircuit ℝ n)

theorem addCircuit (n) : Within (2^n) (fun p : Level n × Level n => p.1+p.2) := by
  induction n with
  | zero => exact ofCircuit Circuit.add
  | succ n ih =>
    have left := ofCircuit (@Circuit.left (Level (n+1)) (Level (n+1)))
    have right := ofCircuit (@Circuit.right (Level (n+1)) (Level (n+1)))
    exact ((ih.app₂ left.fst right.fst).pair (ih.app₂ left.snd right.snd)).weaken (by simp [pow_succ]; omega)

theorem subCircuit (n) : Within (2^n) (fun p : Level n × Level n => p.1-p.2) := by
  induction n with
  | zero => exact ofCircuit Circuit.sub
  | succ n ih =>
    have left := ofCircuit (@Circuit.left (Level (n+1)) (Level (n+1)))
    have right := ofCircuit (@Circuit.right (Level (n+1)) (Level (n+1)))
    exact ((ih.app₂ left.fst right.fst).pair (ih.app₂ left.snd right.snd)).weaken (by simp [pow_succ]; omega)

theorem smulCircuit (n) : Within (2^n) (fun p : ℝ × Level n => p.1 • p.2) := by
  induction n with
  | zero => exact ofCircuit Circuit.mul
  | succ n ih =>
    have l := ofCircuit (@Circuit.left ℝ (Level (n+1)))
    have r := ofCircuit (@Circuit.right ℝ (Level (n+1)))
    exact ((ih.app₂ l r.fst).pair (ih.app₂ l r.snd)).weaken (by simp [pow_succ]; omega)

theorem dotCircuit (n) : Within (2*2^n-1) (fun p : Level n × Level n => dot n p.1 p.2) := by
  induction n with
  | zero => exact ofCircuit Circuit.mul
  | succ n ih =>
    have l := ofCircuit (@Circuit.left (Level (n+1)) (Level (n+1)))
    have r := ofCircuit (@Circuit.right (Level (n+1)) (Level (n+1)))
    apply ((ofCircuit Circuit.add).app₂ (ih.app₂ l.fst r.fst) (ih.app₂ l.snd r.snd)).weaken
    have : 0 < 2^n := Nat.pow_pos (by decide)
    simp [pow_succ]
    omega

abbrev Inputs (n : ℕ) := Level (n+1) × Level (n+1)
abbrev Results (n : ℕ) := Level n × Level n × Level n

def splitProducts (n) (x : Inputs n) : Results n × Inputs n :=
  ((product n x.1.1 x.2.1, product n x.1.2 x.2.2,
    product n (x.1.1+x.1.2) (x.2.1+x.2.2)), x)

def combine (n) (x : Results n × Inputs n) : Level (n+1) :=
  merge n x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 x.1.1 x.1.2.1 x.1.2.2

theorem splitCircuit (n k) (ih : Within k (fun p : Level n × Level n => product n p.1 p.2)) :
    Within (3*k+2*2^n) (splitProducts n) := by
  have l := ofCircuit (@Circuit.left (Level (n+1)) (Level (n+1)))
  have r := ofCircuit (@Circuit.right (Level (n+1)) (Level (n+1)))
  have ac := ih.app₂ l.fst r.fst
  have bd := ih.app₂ l.snd r.snd
  have total := ih.app₂ ((addCircuit n).app₂ l.fst l.snd) ((addCircuit n).app₂ r.fst r.snd)
  exact ((ac.pair (bd.pair total)).pair (ofCircuit Circuit.wire)).weaken (by omega)

theorem twice {A : Type} {f : A → ℝ} {i} (h : Within i f) :
    Within (i+1) (fun x => 2*f x) := by
  exact ((ofCircuit Circuit.mul).app₂ (ofCircuit (Circuit.const 2)) h).weaken (by omega)

theorem combineCircuit (n) : Within (48*2^n) (combine n) := by
  have outputs := ofCircuit (@Circuit.left (Results n) (Inputs n))
  have inputs := ofCircuit (@Circuit.right (Results n) (Inputs n))
  have a := inputs.fst.fst
  have b := inputs.fst.snd
  have c := inputs.snd.fst
  have d := inputs.snd.snd
  have p := outputs.fst
  have q := outputs.snd.fst
  have r := outputs.snd.snd
  have bd := (twice ((dotCircuit n).app₂ b d)).seq (scalarCircuit n)
  have ad := (twice ((dotCircuit n).app₂ a d)).seq (scalarCircuit n)
  have rb := (smulCircuit n).app₂ (twice (b.seq (reCircuit n))) d
  have rd := (smulCircuit n).app₂ (twice (d.seq (reCircuit n))) a
  have ra := (smulCircuit n).app₂ (twice (a.seq (reCircuit n))) d
  have rc := (smulCircuit n).app₂ (twice (c.seq (reCircuit n))) b
  have first := (subCircuit n).app₂ ((addCircuit n).app₂ ((subCircuit n).app₂ p q) rb) bd
  have sums := (addCircuit n).app₂ ((addCircuit n).app₂ rd ra) rc
  have low := (subCircuit n).app₂ ((addCircuit n).app₂ p q) r
  have second := (subCircuit n).app₂ ((addCircuit n).app₂ low sums) ad
  exact (first.pair second).weaken (by have := Nat.pow_pos (n := n) (by decide : 0 < 2); omega)

def work : ℕ → ℕ
  | 0 => 1
  | n+1 => 3*work n + 50*2^n

theorem work_eq (n) : work n + 50*2^n = 51*3^n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [work, pow_succ]; omega

theorem fast (n) : Within (work n) (fun p : Level n × Level n => product n p.1 p.2) := by
  induction n with
  | zero => exact ofCircuit Circuit.mul
  | succ n ih =>
    have step := (splitCircuit n _ ih).seq (combineCircuit n)
    have eqn : (fun x => combine n (splitProducts n x)) =
        (fun p : Inputs n => product (n+1) p.1 p.2) := by
      funext x
      exact merge_correct n x.1.1 x.1.2 x.2.1 x.2.2
    rw [eqn] at step
    exact step.weaken (by simp only [work]; omega)

end
end OMA.CayleyFast

open OMA.CayleyFast in
theorem OMA.solution : type_of% @OMA.S_mo_458602.main := by
  refine ⟨3, by norm_num, by norm_num, 51, fun n => ?_⟩
  obtain ⟨k,hk,hc⟩ := fast n
  refine ⟨k, ?_, hc⟩
  have h := work_eq n
  exact_mod_cast (show k ≤ 51*3^n by omega)
