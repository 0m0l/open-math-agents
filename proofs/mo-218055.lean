import OMAStatements.S_mo_218055

-- Credit: @mjkang-estrella

open Real Filter Topology OMA.S_mo_218055

noncomputable section
namespace OMA.S_mo_218055
/-- Average entropy of a block with the scenery held fixed. -/
def S (n : ℕ) := (scenery n).avg fun y =>
  entropy (fun f => (paths n).avg fun w => f (readColors y 0 w))

end OMA.S_mo_218055

namespace OMA.S_mo_218055.Draw

variable {α β : Type} (d : Draw α) (f g : α → ℝ)

def Has (a : α) : Draw α → Prop
  | .pure x => a = x
  | .coin l r => Has a l ∨ Has a r

instance : Membership α (Draw α) := ⟨fun d a => Has a d⟩

lemma avg_map (u : α → β) (k : β → ℝ) :
    (d.map u).avg k = d.avg (fun a => k (u a)) := by
  induction d <;> simp_all [map, avg]

lemma avg_const (c : ℝ) : d.avg (fun _ => c) = c := by
  induction d <;> simp_all [avg]

lemma mono {f g : α → ℝ} (h : ∀ a ∈ d, f a ≤ g a) : d.avg f ≤ d.avg g := by
  induction d with
  | pure a => exact h a rfl
  | coin l r ih jh =>
    rw [avg, avg]
    gcongr
    · exact ih fun a ha => h a (Or.inl ha)
    · exact jh fun a ha => h a (Or.inr ha)

lemma congr {f g : α → ℝ} (h : ∀ a ∈ d, f a = g a) : d.avg f = d.avg g :=
  le_antisymm (d.mono fun a ha => (h a ha).le) (d.mono fun a ha => (h a ha).ge)

lemma add : d.avg (fun a => f a + g a) = d.avg f + d.avg g := by
  induction d <;> simp_all [avg]; ring

lemma sub : d.avg (fun a => f a - g a) = d.avg f - d.avg g := by
  induction d <;> simp_all [avg]; ring

lemma mul (c : ℝ) : d.avg (fun a => f a * c) = d.avg f * c := by
  induction d <;> simp_all [avg]; ring

lemma div (c : ℝ) : d.avg (fun a => f a / c) = d.avg f / c := by
  simp only [div_eq_mul_inv, mul]

lemma comm (e : Draw β) (F : α → β → ℝ) :
    d.avg (fun a => e.avg (F a)) = e.avg (fun b => d.avg fun a => F a b) := by
  induction d with
  | pure a => rfl
  | coin l r ih jh => simp only [avg, ih, jh, div, add]

lemma nonneg {f : α → ℝ} (h : ∀ a ∈ d, 0 ≤ f a) : 0 ≤ d.avg f := by
  simpa only [avg_const] using d.mono (f := fun _ => 0) h

lemma pos {f : α → ℝ} (h : ∀ a, 0 ≤ f a) {a : α} (ha : a ∈ d) (hp : 0 < f a) :
    0 < d.avg f := by
  induction d with
  | pure x => rwa [avg, ← (show a = x from ha)]
  | coin l r ih jh =>
    have hl := l.nonneg (f := f) fun x _ => h x
    have hr := r.nonneg (f := f) fun x _ => h x
    rw [avg]
    rcases (show a ∈ l ∨ a ∈ r from ha) with ha|ha
    · linarith [ih ha]
    · linarith [jh ha]

lemma mem_map {b : β} (u : α → β) : b ∈ d.map u ↔ ∃ a ∈ d, u a = b := by
  induction d with
  | pure x => simp [map, Membership.mem, Has, eq_comm]
  | coin l r ih jh =>
    change (b ∈ l.map u ∨ b ∈ r.map u) ↔ ∃ a, (a ∈ l ∨ a ∈ r) ∧ u a = b
    rw [ih, jh]
    grind

end OMA.S_mo_218055.Draw

namespace SceneryEntropy
open OMA.S_mo_218055.Draw

variable {α β γ : Type}

def bind (f : α → Draw β) : Draw α → Draw β
  | .pure a => f a
  | .coin l r => .coin (bind f l) (bind f r)

lemma bind_avg (d : Draw α) (f : α → Draw β) (g : β → ℝ) :
    (bind f d).avg g = d.avg (fun a => (f a).avg g) := by
  induction d <;> simp_all [bind, avg]

lemma bind_mem (d : Draw α) (f : α → Draw β) (b : β) :
    b ∈ bind f d ↔ ∃ a ∈ d, b ∈ f a := by
  induction d with
  | pure x => simp [bind, Membership.mem, Has]
  | coin l r ih jh =>
    change (b ∈ bind f l ∨ b ∈ bind f r) ↔ ∃ a, (a ∈ l ∨ a ∈ r) ∧ b ∈ f a
    rw [ih, jh]
    grind

section
variable [DecidableEq α] [DecidableEq β]

def mass (d : Draw α) (x : α) : ℝ := d.avg fun a => if a = x then 1 else 0

def sh (d : Draw α) := d.avg fun a => -log (mass d a)

lemma mass_pos {d : Draw α} {a : α} (h : a ∈ d) : 0 < mass d a := by
  unfold mass
  exact d.pos (by intro; split <;> norm_num) h (by simp)

lemma mass_zero {d : Draw α} {a : α} (h : a ∉ d) : mass d a = 0 := by
  unfold mass
  exact (d.congr (g := fun _ => 0) (fun x hx => if_neg (by rintro rfl; contradiction))).trans
    (d.avg_const 0)

lemma sh_congr (d e : Draw α) (h : ∀ k, d.avg k = e.avg k) : sh d = sh e := by
  have hp : mass d = mass e := funext fun _ => h _
  unfold sh
  rw [hp, h]

lemma ratio (d e : Draw α) :
    d.avg (fun a => mass e a / mass d a) ≤ 1 := by
  have eq (a : α) :
      mass e a / mass d a =
        e.avg (fun b => (if a = b then (1 : ℝ) else 0) / mass d a) := by
    simp only [mass, div, eq_comm]
  simp_rw [eq]
  rw [comm]
  refine le_trans (b := e.avg (fun _ => 1)) (e.mono ?_) (e.avg_const 1).le
  intro b _
  have hc : d.avg (fun a => (if a = b then (1 : ℝ) else 0) / mass d a) =
      mass d b / mass d b := by
    unfold mass
    rw [← div]
    apply d.congr
    intro a _
    by_cases hab : a = b <;> simp [hab]
  rw [hc]
  by_cases hb : mass d b = 0
  · simp [hb]
  · exact (div_self hb).le

lemma gibbs (d e : Draw α) (hs : ∀ a ∈ d, a ∈ e) :
    sh d ≤ d.avg (fun a => -log (mass e a)) := by
  have h := d.mono (f := fun a => -log (mass d a) - -log (mass e a))
    (g := fun a => mass e a / mass d a - 1) fun a ha => by
      have hp := mass_pos ha
      have hq := mass_pos (hs a ha)
      have hl := log_le_sub_one_of_pos (div_pos hq hp)
      rw [log_div hq.ne' hp.ne'] at hl
      linarith
  rw [sub, sub, avg_const] at h
  unfold sh
  linarith [ratio d e]

def joinD (d : Draw γ) (f : γ → α) (e : γ → Draw β) : Draw (α × β) :=
  bind (fun a => (e a).map (fun b => (f a, b))) d

lemma joint_mass (d : Draw γ) (f : γ → α) (e : γ → Draw β) (x : α) (y : β) :
    mass (joinD d f e) (x,y) = d.avg fun a => if f a = x then mass (e a) y else 0 := by
  simp only [mass, joinD, bind_avg, avg_map]
  apply d.congr
  intro a _
  by_cases h : f a = x <;> simp [h, avg_const]

lemma joint_lower (d : Draw γ) (f : γ → α) (e : γ → Draw β) :
    sh (d.map f) + d.avg (fun a => sh (e a)) ≤ sh (joinD d f e) := by
  let J := joinD d f e
  let F := d.map f
  change sh F + _ ≤ sh J
  unfold sh
  conv_lhs => lhs; change (d.map f).avg _; rw [avg_map]
  conv_rhs => change (joinD d f e).avg _; simp only [joinD, bind_avg, avg_map]
  rw [← add]
  apply d.mono
  intro a ha
  let x := f a
  let w := e a
  have hx : 0 < mass F x := mass_pos ((d.mem_map f).mpr ⟨a,ha,rfl⟩)
  have hr : w.avg (fun b => mass J (x,b) / mass w b) ≤ mass F x := by
    simp only [J, joint_mass, ← Draw.div]
    rw [comm]
    simp only [F, mass, avg_map]
    apply d.mono
    intro c _
    by_cases h : f c = x
    · simp only [h, if_true]
      exact ratio w (e c)
    · simp [h, avg_const]
  have h := w.mono
    (f := fun b => -log (mass F x) + -log (mass w b) - -log (mass J (x,b)))
    (g := fun b => mass J (x,b) / mass w b / mass F x - 1) fun b hb => by
      have hb' := mass_pos hb
      have hj : 0 < mass J (x,b) := mass_pos ((bind_mem _ _ _).mpr
        ⟨a, ha, ((e a).mem_map _).mpr ⟨b, hb, rfl⟩⟩)
      have hl := log_le_sub_one_of_pos (div_pos (div_pos hj hb') hx)
      rw [log_div (div_pos hj hb').ne' hx.ne', log_div hj.ne' hb'.ne'] at hl
      linarith
  rw [sub, add, avg_const, sub, avg_const, div] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr ((div_le_one hx).mpr hr)))

lemma joint_upper (d : Draw (α × β)) :
    sh d ≤ sh (d.map Prod.fst) + sh (d.map Prod.snd) := by
  let u := d.map Prod.fst
  let v := d.map Prod.snd
  let e := joinD u id (fun _ => v)
  have hp (x : α) (y : β) : mass e (x,y) = mass u x * mass v y := by
    rw [show e = joinD u id (fun _ => v) from rfl, joint_mass]
    change u.avg _ = u.avg _ * _
    rw [← mul]
    apply u.congr
    intro a _
    simp only [id_eq]
    split <;> simp
  have hm (a : α × β) (ha : a ∈ d) : a.1 ∈ u ∧ a.2 ∈ v :=
    ⟨(d.mem_map _).mpr ⟨a,ha,rfl⟩, (d.mem_map _).mpr ⟨a,ha,rfl⟩⟩
  refine (gibbs d e ?_).trans_eq ?_
  · intro a ha
    exact (bind_mem _ _ _).mpr ⟨_, (hm a ha).1, (v.mem_map _).mpr ⟨_, (hm a ha).2,rfl⟩⟩
  · unfold sh
    rw [avg_map, avg_map, ← add]
    apply d.congr
    rintro ⟨x,y⟩ ha
    have h := hm _ ha
    rw [hp, log_mul (mass_pos h.1).ne' (mass_pos h.2).ne']
    exact neg_add _ _

end

/- Independent fair colors viewed from a possibly translated origin. -/

def fresh (i : ℤ) (g : Env → ℝ) (y : Env) :=
  (g (Function.update y i true) + g (Function.update y i false)) / 2

def LocalTo (L : List ℤ) (g : Env → ℝ) : Prop :=
  ∀ y y' : Env, (∀ i ∈ L, y i = y' i) → g y = g y'

def FairOn (d : Draw Env) (L : List ℤ) : Prop :=
  ∀ i ∈ L, ∀ g : Env → ℝ, d.avg (fresh i g) = d.avg g

lemma paint_cons (i : ℤ) (L : List ℤ) (f : Env → ℝ) :
    (paint (i :: L)).avg f = (paint L).avg (fresh i f) := by
  unfold fresh
  simp only [paint, avg, avg_map, div, add]

lemma paint_fair (L : List ℤ) : FairOn (paint L) L := by
  induction L with
  | nil => simp [FairOn]
  | cons i L ih =>
    intro j hj f
    rw [paint_cons, paint_cons]
    by_cases he : i = j
    · subst j
      apply Draw.congr
      intro y _
      simp [fresh]
    · have hc : fresh i (fresh j f) = fresh j (fresh i f) := by
        funext y
        simp only [fresh, Function.update_comm he]
        ring
      rw [hc]
      exact ih j ((List.mem_cons.mp hj).resolve_left (Ne.symm he)) _

def fill (f : Env → ℝ) : List ℤ → Env → ℝ
  | [], y => f y
  | i :: L, y => fresh i (fill f L) y

lemma fill_avg {d : Draw Env} {L : List ℤ} (h : FairOn d L) (f : Env → ℝ) :
    d.avg (fill f L) = d.avg f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change d.avg (fresh i (fill f L)) = d.avg f
    rw [h i (by simp)]
    apply ih
    exact fun j hj => h j (by simp [hj])

lemma fill_eq {L : List ℤ} {f : Env → ℝ} (hf : LocalTo L f) (I : List ℤ)
    (y y' : Env) (hy : ∀ i ∈ L, i ∉ I → y i = y' i) :
    fill f I y = fill f I y' := by
  induction I generalizing y y' with
  | nil => exact hf y y' fun i hi => hy i hi (by simp)
  | cons i I ih =>
    have he (b : Bool) :
        fill f I (Function.update y i b) = fill f I (Function.update y' i b) := by
      apply ih
      intro j hj hji
      by_cases h : j = i
      · simp [h]
      · simp [h, hy j hj (by simp [h,hji])]
    simp only [fill, fresh, he]

lemma fair_avg {L : List ℤ} {f : Env → ℝ} (hf : LocalTo L f)
    {d : Draw Env} (hd : FairOn d L) (y : Env) : d.avg f = fill f L y := by
  rw [← fill_avg hd f]
  exact (d.congr (g := fun _ => fill f L y)
    fun y' _ => fill_eq hf L y' y (fun i hi hn => (hn hi).elim)).trans (d.avg_const _)

lemma fill_lb {f : Env → ℝ} (hf : ∀ y, 0 ≤ f y) (L : List ℤ) (y : Env) :
    f y / 2 ^ L.length ≤ fill f L y := by
  induction L generalizing y with
  | nil => simp [fill]
  | cons i L ih =>
    have hn (b : Bool) : 0 ≤ fill f L (Function.update y i b) :=
      le_trans (div_nonneg (hf _) (by positivity)) (ih _)
    have self : Function.update y i (y i) = y := by simp
    simp only [List.length_cons, pow_succ, fill, fresh]
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    cases hy : y i
    · rw [hy] at self
      rw [self]
      exact le_add_of_nonneg_of_le (hn _) (ih y)
    · rw [hy] at self
      rw [self]
      exact le_add_of_le_of_nonneg (ih y) (hn _)

lemma box_mem (l r : ℕ) (i : ℤ) :
    i ∈ box l r ↔ -(l : ℤ) ≤ i ∧ i ≤ (r : ℤ) := by
  simp only [box, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨(i+l).toNat, by omega, by omega⟩

def shift (z : ℤ) (y : Env) : Env := fun i => y (z+i)

lemma shifted (m n : ℕ) (z : ℤ) (hz : -(m : ℤ) ≤ z ∧ z ≤ m) (f : Env → ℝ)
    (hf : LocalTo (box n n) f) :
    (scenery (m+n)).avg (fun y => f (shift z y)) = (scenery n).avg f := by
  have hs : FairOn ((scenery (m+n)).map (shift z)) (box n n) := by
    intro i hi g
    rw [box_mem] at hi
    have hm : z + i ∈ box (m+n) (m+n) := by rw [box_mem]; omega
    have he (y : Env) (b : Bool) :
        Function.update (shift z y) i b = shift z (Function.update y (z+i) b) := by
      funext j
      by_cases hj : j = i
      · simp [hj,shift]
      · simp [shift,hj]
    rw [avg_map, avg_map]
    refine Eq.trans ?_ (
      paint_fair _ _ hm (fun y => g (shift z y)))
    apply Draw.congr
    intro y _
    simp only [fresh, he]
  rw [← avg_map (u := shift z), fair_avg hf hs (fun _ => false),
    scenery, fair_avg hf (paint_fair _) (fun _ => false)]

/- Geometry of a walk. Prepending a step gives a reflected walk for its maximum. -/

lemma path_length {n : ℕ} {w : Word} (hw : w ∈ paths n) : w.length = n := by
  induction n generalizing w with
  | zero =>
    have he : w = [] := hw
    simp [he]
  | succ n ih =>
    change w ∈ (paths n).map (true :: ·) ∨ w ∈ (paths n).map (false :: ·) at hw
    rw [Draw.mem_map, Draw.mem_map] at hw
    rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;> simp [ih hv]

lemma paths_append (m n : ℕ) (g : Word → ℝ) :
    (paths (m+n)).avg g = (paths m).avg (fun v => (paths n).avg fun w => g (v ++ w)) := by
  induction m generalizing g with
  | zero => simp [paths, avg]
  | succ m ih => simp only [Nat.succ_add, paths, avg, avg_map, ih, List.cons_append]

def reach (b : Bool) : Word → ℕ
  | [] => 0
  | c :: w => if c = b then reach b w + 1 else reach b w - 1

lemma reach_le (b : Bool) (w : Word) : reach b w ≤ w.length := by
  induction w with
  | nil => simp [reach]
  | cons c w ih => simp only [reach, List.length_cons]; split <;> omega

lemma reach_sq (b : Bool) (n : ℕ) :
    (paths n).avg (fun w => (reach b w : ℝ)^2) ≤ n := by
  induction n with
  | zero => simp [paths, avg, reach]
  | succ n ih =>
    have he : (paths n.succ).avg (fun w => (reach b w : ℝ)^2) =
        (paths n).avg (fun w => ((reach b (true :: w) : ℝ)^2 +
          (reach b (false :: w) : ℝ)^2)/2) := by
      simp only [paths, avg, avg_map, div, add]
    rw [he, Nat.cast_succ]
    refine le_trans ?_ (add_le_add ih (le_refl (1 : ℝ)))
    rw [← (paths n).avg_const 1, ← add]
    apply Draw.mono
    intro w _
    have h (r : ℕ) : (((r+1:ℕ) : ℝ)^2 + ((r-1:ℕ) : ℝ)^2)/2 ≤ (r : ℝ)^2 + 1 := by
      cases r
      · norm_num
      · simp only [Nat.add_sub_cancel, Nat.cast_succ]
        linarith
    cases b <;> simp only [reach, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
    · rw [add_comm]
      exact h _
    · exact h _

lemma reach_avg (b : Bool) (n : ℕ) :
    (paths n).avg (fun w => (reach b w : ℝ)) ≤ √n := by
  apply Real.le_sqrt_of_sq_le
  let X : Word → ℝ := fun w => (reach b w : ℝ)
  let t := (paths n).avg X
  have h := (paths n).nonneg (f := fun w => (X w)^2 - X w * (2*t) + t^2)
    fun w _ => by nlinarith [sq_nonneg (X w - t)]
  rw [add, sub, avg_const, mul] at h
  change t^2 ≤ _
  have he : (paths n).avg (fun w => (X w)^2) ≤ n := reach_sq b n
  change 0 ≤ _ - t * (2*t) + t^2 at h
  linarith

def finish : ℤ → Word → ℤ
  | z, [] => z
  | z, b :: w => finish (if b then z+1 else z-1) w

lemma finish_range (z : ℤ) (w : Word) :
    z - (w.length : ℤ) ≤ finish z w ∧ finish z w ≤ z + w.length := by
  induction w generalizing z with
  | nil => simp [finish]
  | cons c w ih =>
    cases c <;> simp [finish] <;> first | omega | exact (by
      have h := ih (z + 1)
      have k := ih (z - 1)
      omega)

lemma read_len (y : Env) (z : ℤ) (w : Word) : (readColors y z w).length = w.length := by
  induction w generalizing z <;> simp_all [readColors]

lemma read_append (y : Env) (z : ℤ) (v w : Word) :
    readColors y z (v ++ w) = readColors y z v ++ readColors y (finish z v) w := by
  induction v generalizing z <;> simp_all [readColors,finish]

lemma read_shift (y : Env) (z i : ℤ) (w : Word) :
    readColors (shift z y) i w = readColors y (z+i) w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [readColors, shift, ih, add_assoc, ← add_sub_assoc]

lemma read_local (y y' : Env) (z : ℤ) (w : Word)
    (h : ∀ i : ℤ, z - reach false w ≤ i → i ≤ z + reach true w → y i = y' i) :
    readColors y z w = readColors y' z w := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    rw [readColors, readColors, h z (by omega) (by omega)]
    congr 1
    apply ih
    intro i hi hj
    cases b <;> simp [reach] at hi hj h <;> apply h <;> omega

lemma read_support {n : ℕ} (w : Word) (hw : w ∈ paths n) (y y' : Env)
    (hy : ∀ i ∈ box n n, y i = y' i) : readColors y 0 w = readColors y' 0 w := by
  apply read_local
  intro i hi hj
  apply hy
  rw [box_mem]
  have hl := reach_le false w
  have hr := reach_le true w
  have hn := path_length hw
  omega

/- Block laws, including their factorization when a walk is cut in two. -/

def fixed (n : ℕ) (y : Env) (z : ℤ) := (paths n).map (readColors y z)

def colors (n : ℕ) := bind (fun y => fixed n y 0) (scenery n)

def pairFixed (m n : ℕ) (y : Env) := joinD (paths m) (readColors y 0)
  (fun v => fixed n y (finish 0 v))

def pairs (m n : ℕ) := bind (pairFixed m n) (scenery (m+n))

lemma H_eq (n : ℕ) : H n = sh (colors n) := by
  simp only [H, entropy, block, sh, mass, colors, fixed, bind_avg, avg_map]

lemma S_eq (n : ℕ) : S n = (scenery n).avg fun y => sh (fixed n y 0) := by
  simp only [S, entropy, sh, mass, fixed, avg_map]

lemma fixed_local (n : ℕ) (g : Word → ℝ) : LocalTo (box n n)
    (fun y => (fixed n y 0).avg g) := by
  intro y y' hy
  simp only [fixed, avg_map]
  apply Draw.congr
  intro w hw
  rw [read_support _ hw y y' hy]

lemma fixed_sh_local (n : ℕ) : LocalTo (box n n) (fun y => sh (fixed n y 0)) := by
  intro y y' hy
  exact sh_congr _ _ (fun k => fixed_local n k y y' hy)

lemma fixed_shift (n : ℕ) (z : ℤ) (y : Env) :
    fixed n y z = fixed n (shift z y) 0 := by
  unfold fixed
  have he : readColors (shift z y) 0 = readColors y z := by
    funext w
    simp [read_shift]
  rw [he]

lemma average_at_zero (m n : ℕ) (g : Env → ℝ) (h : LocalTo (box m m) g) :
    (scenery (m+n)).avg g = (scenery m).avg g := by
  rw [Nat.add_comm]
  simpa [show shift 0 = id from by ext; simp [shift]] using shifted n m 0 (by omega) g h

lemma average_at_end (m n : ℕ) (v : Word) (hv : v ∈ paths m)
    (g : Env → ℝ) (h : LocalTo (box n n) g) :
    (scenery (m+n)).avg (fun y => g (shift (finish 0 v) y)) = (scenery n).avg g :=
  shifted m n _ (by have := finish_range 0 v; have := path_length hv; omega) g h

lemma pair_len {m n : ℕ} {y : Env} {x : Word × Word}
    (hx : x ∈ pairFixed m n y) : x.1.length = m := by
  unfold pairFixed joinD at hx
  rw [bind_mem] at hx
  obtain ⟨w, hw, hx⟩ := hx
  rw [Draw.mem_map] at hx
  obtain ⟨b,_,rfl⟩ := hx
  exact (read_len _ _ _).trans (path_length hw)

lemma split_avg (m n : ℕ) (y : Env) (k : Word → ℝ) :
    (fixed (m+n) y 0).avg k =
      (pairFixed m n y).avg (fun p => k (p.1 ++ p.2)) := by
  simp only [fixed, avg_map, paths_append m n, read_append, pairFixed, joinD, bind_avg]

lemma split_sh (m : ℕ) (d : Draw Word) (e : Draw (Word × Word))
    (hlen : ∀ x ∈ e, x.1.length = m)
    (he : ∀ k, d.avg k = e.avg fun p => k (p.1 ++ p.2)) :
    sh d = sh e := by
  unfold sh
  rw [he]
  apply Draw.congr
  rintro ⟨v,w⟩ hx
  have hm : mass d (v++w) = mass e (v,w) := by
    unfold mass
    rw [he]
    apply Draw.congr
    rintro ⟨u,t⟩ hy
    have Hlen : u.length = v.length := (hlen _ hy).trans (hlen _ hx).symm
    simp only [Prod.mk.injEq]
    have eq : u ++ t = v ++ w ↔ u = v ∧ t = w := by
      constructor
      · intro h
        exact List.append_inj h Hlen
      · rintro ⟨rfl,rfl⟩
        rfl
    simp only [eq]
  exact congrArg (fun x : ℝ => -log x) hm

lemma H_sub (m n : ℕ) : H (m+n) ≤ H m + H n := by
  rw [H_eq, H_eq, H_eq]
  have h0 : sh (colors (m+n)) = sh (pairs m n) := by
    apply split_sh m
    · intro x hx
      obtain ⟨y,_,hy⟩ := (bind_mem _ _ _).mp hx
      exact pair_len hy
    · intro k
      simp only [colors, pairs, bind_avg, split_avg]
  have h₁ : sh ((pairs m n).map Prod.fst) = sh (colors m) := by
    apply sh_congr
    intro k
    simp only [pairs, pairFixed, joinD, avg_map, bind_avg, avg_const, colors]
    simpa only [fixed, avg_map] using average_at_zero m n _ (fixed_local m k)
  have h₂ : sh ((pairs m n).map Prod.snd) = sh (colors n) := by
    apply sh_congr
    intro k
    simp only [pairs, pairFixed, joinD, avg_map, bind_avg, colors]
    rw [comm]
    refine Eq.trans ?_ ((paths m).avg_const _)
    apply Draw.congr
    intro v hv
    simp_rw [fixed_shift n (finish 0 v)]
    exact average_at_end m n v hv _ (fixed_local n k)
  rw [h0, ← h₁, ← h₂]
  exact joint_upper _

lemma S_super (m n : ℕ) : S m + S n ≤ S (m+n) := by
  rw [S_eq, S_eq, S_eq]
  rw [← average_at_zero m n _ (fixed_sh_local m)]
  have h : (scenery n).avg (fun y => sh (fixed n y 0)) =
      (scenery (m+n)).avg (fun y => (paths m).avg (fun w => sh (fixed n y (finish 0 w)))) := by
    symm
    rw [comm]
    refine Eq.trans ?_ ((paths m).avg_const _)
    apply Draw.congr
    intro w hw
    simp_rw [fixed_shift n (finish 0 w)]
    exact average_at_end m n w hw _ (fixed_sh_local n)
  rw [h, ← add]
  apply Draw.mono
  intro y _
  rw [split_sh m _ (pairFixed m n y) (fun _ hx => pair_len hx) (split_avg m n y)]
  exact joint_lower (paths m) (readColors y 0) (fun w => fixed n y (finish 0 w))

lemma S_le_H (n : ℕ) : S n ≤ H n := by
  rw [S_eq, H_eq]
  change _ ≤ (colors n).avg _
  conv_rhs => unfold colors; rw [bind_avg]
  apply Draw.mono
  intro y hy
  exact gibbs (fixed n y 0) (colors n) fun w hw => (bind_mem _ _ _).mpr ⟨y,hy,hw⟩

/- The entropy cost of not being told the scenery. -/

def width (w : Word) := reach false w + reach true w + 1

def choices (w : Word) := (2:ℝ)^width w

lemma choices_pos (w : Word) : 0 < choices w := by unfold choices; positivity

lemma agree_prob {n : ℕ} (y : Env) {w : Word} (hw : w ∈ paths n) (v : Word) :
    (if readColors y 0 w = v then (1:ℝ) else 0) / choices w ≤
    (scenery n).avg (fun s => if readColors s 0 w = v then 1 else 0) := by
  let f := fun s : Env => if readColors s 0 w = v then (1:ℝ) else 0
  let L := box (reach false w) (reach true w)
  have hf : LocalTo L f := by
    intro s t h
    have he : readColors s 0 w = readColors t 0 w := by
      apply read_local
      intro i hi hj
      apply h
      unfold L
      rw [box_mem]
      omega
    simp only [f, he]
  have hd : FairOn (scenery n) L := by
    intro i hi
    apply paint_fair
    unfold L at hi
    rw [box_mem] at hi ⊢
    have h := reach_le false w
    have h' := reach_le true w
    have := path_length hw
    omega
  rw [fair_avg hf hd y]
  have he : choices w = 2 ^ L.length := by simp [choices, width, L, box]
  rw [he]
  exact fill_lb (f := f) (fun s => by unfold f; split <;> norm_num) L y

lemma weighted_mass (n : ℕ) (y : Env) (v : Word) :
    (paths n).avg (fun w => (if readColors y 0 w = v then (1:ℝ) else 0) / choices w)
      ≤ mass (colors n) v := by
  simp only [mass, colors, bind_avg, fixed, avg_map]
  conv_rhs => rw [comm]
  exact Draw.mono _ fun w hw => agree_prob y hw v

lemma weighted_ratio (n : ℕ) (y : Env) (hy : y ∈ scenery n) :
    (paths n).avg (fun w =>
      mass (fixed n y 0) (readColors y 0 w) / mass (colors n) (readColors y 0 w) / choices w)
      ≤ 1 := by
  let d := fixed n y 0
  let p := mass (colors n)
  let f := readColors y 0
  have hs : ∀ v ∈ d, 0 < p v := fun v hv => mass_pos ((bind_mem _ _ _).mpr ⟨y,hy,hv⟩)
  have he (w : Word) :
      mass (fixed n y 0) (f w) / p (f w) / choices w =
      d.avg (fun v => ((if f w = v then (1:ℝ) else 0) / choices w) / p v) := by
    change d.avg _ / _ / _ = _
    rw [← div, ← div]
    apply Draw.congr
    intro v _
    by_cases h : f w = v
    · subst v
      simp
      ring
    · simp [h, Ne.symm h]
  change (paths n).avg (fun w => mass (fixed n y 0) (f w) / p (f w) / choices w) ≤ _
  simp_rw [he]
  rw [comm]
  refine le_trans (b := d.avg (fun _ => 1)) (d.mono ?_) (d.avg_const 1).le
  intro v hv
  rw [div]
  exact (div_le_one (hs v hv)).mpr (weighted_mass n y v)

lemma log_choices_avg (n : ℕ) :
    (paths n).avg (fun w => log (choices w)) ≤ (2 * √n + 1) * log 2 := by
  simp only [choices, log_pow, width, Nat.cast_add, Nat.cast_one, mul, add, avg_const]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  linarith [reach_avg true n, reach_avg false n]

lemma point_cost (n : ℕ) (y : Env) (hy : y ∈ scenery n) :
    (fixed n y 0).avg (fun v => -log (mass (colors n) v)) - sh (fixed n y 0)
      ≤ (2 * √n + 1) * log 2 := by
  let p := mass (colors n)
  let q := mass (fixed n y 0)
  let f := readColors y 0
  have h := (paths n).mono
    (f := fun w => -log (p (f w)) - -log (q (f w)) - log (choices w))
    (g := fun w => q (f w) / p (f w) / choices w - 1) fun w hw => by
      have hm : f w ∈ fixed n y 0 := ((paths n).mem_map _).mpr ⟨w,hw,rfl⟩
      have hp : 0 < p (f w) := mass_pos ((bind_mem _ _ _).mpr ⟨y,hy,hm⟩)
      have hq : 0 < q (f w) := mass_pos hm
      have hc := choices_pos w
      have hl := log_le_sub_one_of_pos (div_pos (div_pos hq hp) hc)
      rw [log_div (div_pos hq hp).ne' hc.ne', log_div hq.ne' hp.ne'] at hl
      linarith
  rw [sub, sub, sub, avg_const] at h
  have h' := sub_nonpos.mp (h.trans (sub_nonpos.mpr (weighted_ratio n y hy)))
  change (paths n).avg (fun w => -log (p (f w))) - (paths n).avg (fun w => -log (q (f w)))
      ≤ (paths n).avg (fun w => log (choices w)) at h'
  unfold sh
  unfold fixed
  rw [avg_map, avg_map]
  exact h'.trans (log_choices_avg n)

lemma cost (n : ℕ) : H n - S n ≤ (2 * √n + 1) * log 2 := by
  rw [H_eq, S_eq, sh, colors, bind_avg, ← sub]
  exact ((scenery n).mono (g := fun _ => (2 * √n + 1) * log 2) (point_cost n)).trans_eq
    ((scenery n).avg_const _)

/- Numerical anchors from two and three observations. -/

lemma S_two : S 2 = log 2 / 2 := by
  let a := fun y : Env => if y 1 = y (-1) then (0:ℝ) else log 2
  have eq (y : Env) : sh (fixed 2 y 0) = a y := by
    unfold sh mass fixed a
    by_cases h : y 1 = y (-1)
    · norm_num [paths, avg, avg_map, readColors, h]
    · norm_num [paths, avg, avg_map, readColors, h, Ne.symm h, log_div]
  rw [S_eq]
  simp_rw [eq]
  have hf : LocalTo [1,-1] a := by
    intro s t h
    simp only [a, h 1 (by simp), h (-1) (by simp)]
  have hd : FairOn (scenery 2) [1,-1] := by
    intro i hi
    apply paint_fair
    rw [box_mem]
    simp at hi
    omega
  rw [fair_avg hf hd (fun _ => false)]
  norm_num [fill, fresh, a, Function.update_apply]

def rep (k : Word → ℝ) : ℝ :=
  ((k [true,true,true] + k [true,false,true])/2 +
    (k [false,true,false] + k [false,false,false])/2)/2

def indep (k : Word → ℝ) : ℝ :=
  (((k [true,true,true] + k [true,true,false])/2 +
    (k [true,false,true] + k [true,false,false])/2)/2 +
    ((k [false,true,true] + k [false,true,false])/2 +
    (k [false,false,true] + k [false,false,false])/2)/2)/2

lemma rep_avg (k : Word → ℝ) (i : ℤ) (hi : i = 1 ∨ i = -1) :
    (scenery 3).avg (fun y => k [y 0,y i,y 0]) = rep k := by
  have hf : LocalTo [0,i] (fun y => k [y 0,y i,y 0]) := by
    intro s t h
    simp only [h 0 (by simp), h i (by simp)]
  have hd : FairOn (scenery 3) [0,i] := by
    intro j hj
    apply paint_fair
    rw [box_mem]
    simp at hj
    omega
  rw [fair_avg hf hd (fun _ => false)]
  rcases hi with rfl|rfl <;> norm_num [fill, fresh, rep, Function.update_apply]

lemma indep_avg (k : Word → ℝ) (i j : ℤ)
    (hi : (i = 1 ∧ j = 2) ∨ (i = -1 ∧ j = -2)) :
    (scenery 3).avg (fun y => k [y 0,y i,y j]) = indep k := by
  have hf : LocalTo [0,i,j] (fun y => k [y 0,y i,y j]) := by
    intro s t h
    simp only [h 0 (by simp), h i (by simp), h j (by simp)]
  have hd : FairOn (scenery 3) [0,i,j] := by
    intro u hu
    apply paint_fair
    rw [box_mem]
    simp at hu
    omega
  rw [fair_avg hf hd (fun _ => false)]
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [fill, fresh, indep, Function.update_apply]

lemma three_law (k : Word → ℝ) : block 3 k = (indep k + rep k)/2 := by
  unfold block
  rw [comm]
  norm_num [paths, avg, avg_map, readColors]
  rw [rep_avg k 1 (by simp), rep_avg k (-1) (by simp), indep_avg k 1 2 (by simp),
      indep_avg k (-1) (-2) (by simp)]
  ring

/- For the lower bound count the color at the junction as part of the
first block. Given the scenery and the first step this color is fixed,
so dropping it from the second block loses no conditional entropy. -/

lemma read_head {n : ℕ} {w : Word} (h : w ∈ paths (n+1)) (y : Env) (z : ℤ) :
    readColors y z w = y z :: (readColors y z w).tail := by
  have hl := path_length h
  cases w
  · simp at hl
  · rfl

lemma fixed_tail (n : ℕ) (y : Env) (z : ℤ) :
    sh ((fixed (n+1) y z).map List.tail) = sh (fixed (n+1) y z) := by
  let d := fixed (n+1) y z
  have hm (v : Word) (hv : v ∈ d) : v = y z :: v.tail := by
    obtain ⟨w,hw,rfl⟩ := ((paths (n+1)).mem_map _).mp hv
    exact read_head hw y z
  change sh (d.map List.tail) = sh d
  unfold sh mass
  simp only [avg_map]
  apply Draw.congr
  intro a ha
  congr 2
  apply Draw.congr
  intro b hb
  have he : b.tail = a.tail ↔ b = a := by
    constructor
    · intro h
      exact (hm b hb).trans ((congrArg (List.cons (y z)) h).trans (hm a ha).symm)
    · rintro rfl; rfl
  simp only [he]

lemma fixed_step (n : ℕ) (y : Env) :
    sh (fixed 2 y 0) +
    (paths 1).avg (fun w => sh (fixed (n+1) y (finish 0 w))) ≤ sh (fixed (1+(n+1)) y 0) := by
  let f := fun v => [y 0, y (finish 0 v)]
  let e := fun v => (fixed (n+1) y (finish 0 v)).map List.tail
  have h₁ : sh (fixed 2 y 0) = sh ((paths 1).map f) := by
    apply sh_congr
    intro k
    norm_num [fixed, f, paths, readColors, finish, avg, avg_map]
  have h₂ : sh (fixed (1+(n+1)) y 0) = sh (joinD (paths 1) f e) := by
    apply split_sh 2
    · intro x hx
      obtain ⟨v,_,hv⟩ := (bind_mem _ _ _).mp hx
      obtain ⟨b,_,rfl⟩ := ((e v).mem_map _).mp hv
      rfl
    · intro k
      simp only [joinD, fixed, e, bind_avg, avg_map, paths_append 1 (n+1), read_append]
      apply Draw.congr
      intro v hv
      have hlen := path_length hv
      have he : readColors y 0 v = [y 0] := by
        cases v with
        | nil => simp at hlen
        | cons b w =>
          have hw : w = [] := by simpa using hlen
          subst w; rfl
      apply Draw.congr
      intro w hw
      rw [he, read_head hw y (finish 0 v)]
      rfl
  rw [h₁,h₂]
  have h := joint_lower (paths 1) f e
  simp only [e,fixed_tail] at h
  exact h

lemma S_step (n : ℕ) : S 2 + S (n+1) ≤ S (1+(n+1)) := by
  rw [S_eq, S_eq, S_eq]
  have hz := average_at_zero 2 n _ (fixed_sh_local 2)
  rw [show 2+n=1+(n+1) from by omega] at hz
  rw [← hz]
  have hs : (scenery (n+1)).avg (fun y => sh (fixed (n+1) y 0)) =
      (scenery (1+(n+1))).avg (fun y => (paths 1).avg
        (fun w => sh (fixed (n+1) y (finish 0 w)))) := by
    symm
    rw [comm]
    refine Eq.trans ?_ ((paths 1).avg_const _)
    apply Draw.congr
    intro w hw
    simp_rw [fixed_shift (n+1) (finish 0 w)]
    exact average_at_end 1 (n+1) w hw _ (fixed_sh_local _)
  rw [hs, ← add]
  exact Draw.mono _ fun y _ => fixed_step n y

/- For the upper bound, given all later colors, try a predictor that
looks just two observations ahead. The trial law below gives probability
3/4 to a match and 1/4 to a mismatch. -/

def predict (v : Word) := v.tail.headD false

def chance (w : Word) : ℝ :=
  if w.headD false = predict w.tail then 3/4 else 1/4

def trial (v : Word) : Draw Word :=
  .coin (.pure (predict v :: v))
    (.coin (.pure (true :: v)) (.pure (false :: v)))

lemma trial_mass (d : Draw Word) (w : Word) (hw : w ≠ []) :
    mass (bind trial d) w = mass d w.tail * chance w := by
  cases w with
  | nil => contradiction
  | cons b w =>
    unfold mass
    rw [bind_avg, ← mul]
    apply Draw.congr
    intro v _
    by_cases h : v = w
    · subst v
      cases b <;> cases hp : predict w <;> norm_num [chance, trial, avg, hp]
    · simp [trial, avg, h]

lemma tail_law (n : ℕ) (k : Word → ℝ) :
    (colors (1+n)).avg (fun w => k w.tail) = (colors n).avg k := by
  simp only [colors, bind_avg, split_avg 1 n, pairFixed, joinD, avg_map]
  rw [comm]
  refine Eq.trans ?_ ((paths 1).avg_const _)
  apply Draw.congr
  intro v hv
  have he (y : Env) (w : Word) : (readColors y 0 v ++ w).tail = w := by
    have hl := (read_len y 0 v).trans (path_length hv)
    generalize readColors y 0 v = u at *
    cases u with
    | nil => simp at hl
    | cons a t =>
      have ht : t = [] := by simpa using hl
      subst t; rfl
  simp only [he]
  simp_rw [fixed_shift n (finish 0 v)]
  exact average_at_end 1 n v hv _ (fixed_local n k)

lemma chance_append {u : Word} (hu : u.length = 3) (w : Word) :
    chance (u ++ w) = chance u := by
  match u with
  | [] | [_] | [_,_] => simp at hu
  | _::_::_::_ => rfl

def binaryRate := 2 * log 2 - 3 / 4 * log 3

lemma chance_avg (n : ℕ) :
    (colors (1+(n+2))).avg (fun w => -log (chance w)) = binaryRate := by
  let k : Word → ℝ := fun w => -log (chance w)
  have h3 : block 3 k = binaryRate := by
    rw [three_law]
    norm_num [rep, indep, k, chance, predict, log_div, binaryRate]
    have hl : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
    linarith
  rw [show 1+(n+2)=3+n from by omega, ← h3]
  have he (y : Env) : (fixed (3+n) y 0).avg k = (fixed 3 y 0).avg k := by
    rw [split_avg]
    simp only [pairFixed, joinD, bind_avg, avg_map]
    conv_rhs => unfold fixed; rw [avg_map]
    apply Draw.congr
    intro v hv
    have hv' := (read_len y 0 v).trans (path_length hv)
    simp only [k, chance_append hv', avg_const]
  change (colors (3+n)).avg k = _
  rw [colors, bind_avg]
  simp_rw [he]
  rw [average_at_zero 3 n _ (fixed_local 3 k)]
  simp only [fixed, avg_map, block]

lemma supported {n : ℕ} {w : Word} (hw : w ∈ colors n) : w.length = n := by
  obtain ⟨y,_,hw⟩ := (bind_mem _ _ _).mp hw
  obtain ⟨v,hv,rfl⟩ := ((paths n).mem_map _).mp hw
  exact (read_len _ _ _).trans (path_length hv)

lemma H_step (n : ℕ) : H (1+(n+2)) ≤ H (n+2) + binaryRate := by
  let d := colors (1+(n+2))
  let e := colors (n+2)
  have hm {w : Word} (hw : w ∈ d) : 0 < mass e w.tail := by
    have h : mass d w ≤ mass e w.tail := by
      change _ ≤ (colors (n+2)).avg _
      rw [← tail_law (n+2)]
      apply Draw.mono
      intro v _
      by_cases ha : v = w
      · subst v; simp
      · simp only [ha, if_false]; split <;> norm_num
    exact lt_of_lt_of_le (mass_pos hw) h
  have hc (w : Word) : 0 < chance w := by unfold chance; split <;> norm_num
  have hn (w : Word) (hw : w ∈ d) : w ≠ [] := by
    have hl := supported hw
    rintro rfl
    simp at hl
  have hs (w : Word) (hw : w ∈ d) : w ∈ bind trial e := by
    by_contra h
    have h0 := mass_zero h
    rw [trial_mass e w (hn w hw)] at h0
    exact (mul_pos (hm hw) (hc w)).ne' h0
  rw [H_eq, H_eq]
  refine (gibbs d (bind trial e) hs).trans_eq ?_
  change _ = (colors (n+2)).avg _ + _
  rw [← tail_law (n+2), ← chance_avg n, ← add]
  apply Draw.congr
  intro w hw
  rw [trial_mass e w (hn w hw), log_mul (hm hw).ne' (hc w).ne']
  exact neg_add _ _

/- Passage to the entropy rate. -/

lemma sh_nonneg (d : Draw Word) : 0 ≤ sh d := by
  apply Draw.nonneg
  intro a ha
  apply neg_nonneg.mpr
  apply Real.log_nonpos (mass_pos ha).le
  exact (d.mono (g := fun _ => 1) (by intros; split <;> norm_num)).trans_eq (d.avg_const _)

lemma H_bdd : BddBelow (Set.range (fun n : ℕ => H n / n)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  change 0 ≤ H n / n
  rw [H_eq]
  exact div_nonneg (sh_nonneg _) (by positivity)

lemma H_subadd : Subadditive H := H_sub

lemma lower_rate (n : ℕ) (hn : 0 < n) : S n / n ≤ H_subadd.lim := by
  have hs : Subadditive (fun m => -S m) := fun m k => by
    simp only
    linarith [S_super m k]
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have ha := H_subadd.tendsto_lim H_bdd
  have hb := hs.eventually_div_lt_of_div_lt (L := -t) hn.ne' (by simpa [neg_div] using ht')
  obtain ⟨k,hk,hk'⟩ := ((ha.eventually (gt_mem_nhds ht)).and hb).exists
  simp only [neg_div] at hk'
  have hle := div_le_div_of_nonneg_right (S_le_H k) (by positivity : 0 ≤ (k:ℝ))
  linarith

lemma S_growth (n : ℕ) : n * (log 2 / 2) ≤ S (n+1) := by
  induction n with
  | zero =>
    rw [S_eq]
    simpa using Draw.nonneg (scenery 1) (f := fun y => sh (fixed 1 y 0))
      (fun _ _ => sh_nonneg _)
  | succ n ih =>
    have h := S_step n
    rw [Nat.add_comm 1 (n+1), S_two] at h
    push_cast
    linarith

lemma H_growth (n : ℕ) : H (n+2) ≤ H 2 + n * binaryRate := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := H_step n
    rw [show 1+(n+2)=n.succ+2 from by omega] at h
    push_cast
    linarith

lemma below : log 2 / 2 ≤ H_subadd.lim := by
  have ht : Tendsto (fun n : ℕ => log 2 / 2 - (log 2 / 2) / n) atTop (𝓝 (log 2 / 2)) := by
    simpa using (tendsto_const_nhds (x := log 2 / 2)).sub
      (tendsto_const_nhds (x := log 2 / 2) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine le_trans ?_ (lower_rate n hn)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [sub_div' hp.ne', div_le_div_iff_of_pos_right hp]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  push_cast
  linarith [S_growth k]

lemma above : H_subadd.lim ≤ binaryRate := by
  let c := H 2 - 2 * binaryRate
  have ht : Tendsto (fun n : ℕ => binaryRate + c / n) atTop (𝓝 binaryRate) := by
    simpa using (tendsto_const_nhds (x := binaryRate)).add
      (tendsto_const_nhds (x := c) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < n := by omega
  refine le_trans (H_subadd.lim_le_div H_bdd hp.ne') ?_
  have hr : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [add_div' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk
  subst n
  unfold c
  push_cast
  linarith [H_growth k]

lemma interval (n : ℕ) (hn : 0 < n) :
    S n / n ≤ H_subadd.lim ∧ H_subadd.lim ≤ H n / n ∧
    H n / n - S n / n ≤ (2 * √n + 1) * log 2 / n := by
  refine ⟨lower_rate n hn, H_subadd.lim_le_div H_bdd hn.ne', ?_⟩
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (cost n) (by positivity)

lemma modulus (k : ℕ) (hk : 0 < k) :
    let n := (3*k)^2
    H n / n - S n / n ≤ 1 / (k : ℝ) := by
  refine (interval ((3*k)^2) (by positivity)).2.2.trans ?_
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  field_simp
  nlinarith [Real.log_two_lt_d9]

lemma mean_real {α : Type} (d : Draw α) (f : α → ℚ) :
    (d.meanQ f : ℝ) = d.avg fun a => (f a : ℝ) := by
  induction d <;> simp_all [Draw.meanQ, Draw.avg]

lemma hits_map {α β : Type} (d : Draw α) (u : α → β) (f : β → Bool) :
    (d.map u).hits f = d.hits fun a => f (u a) := by
  induction d <;> simp_all [Draw.map, Draw.hits]

lemma count_paths (n : ℕ) (f : Word → Bool) :
    (paths n).avg (fun u => if f u then 1 else 0) =
      ((paths n).hits f : ℝ) / 2 ^ n := by
  induction n generalizing f with
  | zero => simp [paths, Draw.avg, Draw.hits]
  | succ n ih =>
    rw [paths, Draw.avg, Draw.hits, Draw.avg_map, Draw.avg_map, hits_map, hits_map,
      ih (fun u => f (true :: u)), ih (fun u => f (false :: u))]
    push_cast
    rw [pow_succ]
    ring

lemma copies_prob (n : ℕ) (y : Env) (w : Word) :
    (paths n).avg (fun u => if readColors y 0 u = readColors y 0 w then 1 else 0) =
      (copies n y w : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  simpa only [copies, decide_eq_true_eq, Nat.cast_pow, Nat.cast_ofNat] using
    count_paths n (fun u => decide (readColors y 0 u = readColors y 0 w))

lemma copies_pos (n : ℕ) (y : Env) (w : Word) (hw : w ∈ paths n) :
    0 < copies n y w := by
  have hp : 0 < (paths n).avg (fun u => if readColors y 0 u = readColors y 0 w then 1 else 0) :=
    Draw.pos _ (by intro u; split <;> norm_num) hw (by simp)
  rw [copies_prob] at hp
  by_contra! he
  simp [show copies n y w = 0 by omega] at hp

lemma harm_error {m : ℕ} (hm : 0 < m) :
    0 ≤ (harmonic m : ℝ) - log m ∧ (harmonic m : ℝ) - log m ≤ 1 := by
  have h : (m : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  exact ⟨sub_nonneg.mpr ((Real.log_le_log (by positivity) h).trans (log_add_one_le_harmonic m)),
    sub_le_iff_le_add.mpr (harmonic_le_one_add_log m)⟩

lemma avg_error {α : Type} (d : Draw α) {g f : α → ℝ}
    (h : ∀ a ∈ d, |g a - f a| ≤ 1) : |d.avg g - d.avg f| ≤ 1 := by
  rw [← Draw.sub, abs_le]
  exact ⟨(d.avg_const (-1)).symm.le.trans (d.mono fun a ha => (abs_le.mp (h a ha)).1),
    (d.mono (g := fun _ => 1) fun a ha => (abs_le.mp (h a ha)).2).trans_eq (d.avg_const 1)⟩

lemma score_error (n : ℕ) : |(countScore n : ℝ) - S n| ≤ 1 := by
  simp only [countScore, S, entropy, mean_real]
  apply avg_error
  intro y _
  apply avg_error
  intro w hw
  have hw' := copies_pos n y w hw
  have hn' : 0 < (2 ^ n : ℕ) := by positivity
  rw [Rat.cast_sub, copies_prob, Real.log_div (by positivity) (by positivity)]
  obtain ⟨h₁, h₂⟩ := harm_error hw'
  obtain ⟨h₃, h₄⟩ := harm_error hn'
  rw [abs_le]
  constructor <;> linarith

lemma size_pos (j : ℕ) : 0 < sizeAt j := by unfold sizeAt; positivity

lemma size_step (j : ℕ) : sizeAt (j+1) = 4 * sizeAt j := by
  unfold sizeAt
  rw [pow_succ 2 (j+1)]
  ring

lemma four_blocks (n : ℕ) : 4 * S n ≤ S (4*n) := by
  rw [show 4*n = n+n+(n+n) by omega]
  linarith [S_super n n, S_super (n+n) (n+n)]

lemma score_strict (j : ℕ) : (scoreAt j : ℝ) < scoreAt (j+1) := by
  have hn : 0 < sizeAt j := size_pos j
  unfold scoreAt
  rw [size_step]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have ht := (abs_le.mp (score_error (sizeAt j))).2
  have hu := (abs_le.mp (score_error (4 * sizeAt j))).1
  have hs : 4 * ((countScore (sizeAt j) : ℝ) - 2) < countScore (4 * sizeAt j) - (2:ℝ) := by
    linarith [four_blocks (sizeAt j)]
  nlinarith [mul_lt_mul_of_pos_right hs (Nat.cast_pos (α := ℝ) |>.mpr hn)]

lemma summand_pos (j : ℕ) : 0 < (summand j : ℝ) := by
  cases j with
  | zero =>
    rw [summand, scoreAt, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast]
    apply div_pos _ (by exact_mod_cast size_pos 0)
    change 0 < (countScore 36 : ℝ) - 2
    have hs := S_growth 35
    norm_num at hs
    linarith [(abs_le.mp (score_error 36)).1, Real.log_two_gt_d9]
  | succ j =>
    rw [summand, Rat.cast_sub]
    exact sub_pos.mpr (score_strict j)

lemma sum_rational (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), (summand i : ℝ)) = scoreAt j := by
  induction j with
  | zero => simp [summand]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, summand, Rat.cast_sub]
    ring

lemma score_tail (j : ℕ) :
    0 < H_subadd.lim - (scoreAt j : ℝ) ∧
      H_subadd.lim - (scoreAt j : ℝ) ≤ 1 / (2 : ℝ)^j := by
  let n := sizeAt j
  have hp : 0 < n := size_pos j
  have hpos : 0 < (n:ℝ) := by positivity
  have hscore : (scoreAt j : ℝ) = ((countScore n : ℝ) - 2) / n := by
    unfold scoreAt
    push_cast
    rfl
  rw [hscore]
  obtain ⟨hl,hu⟩ := abs_le.mp (score_error n)
  obtain ⟨hl',hu',_⟩ := interval n hp
  have hgap : H n / n - S n / n ≤ 1 / ((2 ^ (j+1) : ℕ) : ℝ) :=
    modulus (2 ^ (j+1)) (by positivity)
  have hsize : 3 / (n:ℝ) ≤ 1 / ((2 ^ (j+1) : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    unfold n sizeAt
    push_cast
    have hk : (1:ℝ) ≤ (2:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
    nlinarith
  have htwo : 1 / (2:ℝ)^j = 2 * (1 / ((2 ^ (j+1) : ℕ) : ℝ)) := by
    push_cast
    rw [pow_succ]
    ring
  constructor
  · apply sub_pos.mpr
    refine lt_of_lt_of_le ?_ hl'
    rw [div_lt_div_iff_of_pos_right hpos]
    linarith
  · have he : S n / n - ((countScore n : ℝ) - 2) / n ≤ 3 / (n:ℝ) := by
      rw [← sub_div, div_le_div_iff_of_pos_right hpos]
      linarith
    linarith

lemma rational_series : HasSum (fun j : ℕ => (summand j : ℝ)) H_subadd.lim := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (summand_pos j).le)]
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun j : ℕ => 1 / (2:ℝ)^j) ?_ ?_
  · intro j
    simp only [sum_rational, Real.dist_eq]
    rw [abs_sub_comm, abs_of_pos (score_tail j).1]
    exact (score_tail j).2
  · exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

end SceneryEntropy
open SceneryEntropy

theorem OMA.solution : type_of% @OMA.S_mo_218055.main := by
  dsimp only
  rw [rational_series.tsum_eq]
  refine ⟨H_subadd.tendsto_lim H_bdd, ?_, ?_, below, above, ?_, ?_⟩
  · intro j
    exact_mod_cast summand_pos j
  · intro j
    rw [sum_rational]
    exact score_tail j
  · linarith [below, Real.log_two_gt_d9]
  · have he := above
    unfold binaryRate at he
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

