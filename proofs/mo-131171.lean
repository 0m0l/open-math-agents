import OMAStatements.S_mo_131171

open OMA.S_mo_131171
namespace OMA_Helpers
variable {S Q : Type} [Group Q] {M : CoxeterMatrix S} (cs : CoxeterSystem M Q)
open scoped Classical
noncomputable section

def mark (t x : Q) : ZMod 2 := if x = t then 1 else 0

def step (t : Q) (i : S) : Function.End (Q × ZMod 2) :=
  fun z => (cs.simple i * z.1, z.2 + mark t (z.1⁻¹ * cs.simple i * z.1))

lemma liftable (t : Q) : M.IsLiftable (step cs t) := by
  intro i j
  let a := cs.simple i
  let b := cs.simple j
  let p := b * a
  have hp : p ^ M i j = 1 := cs.simple_mul_simple_pow' i j
  have he (n : ℕ) : b * (a * b)^n = p^n * b := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; simp [p, mul_assoc]
  funext ⟨x,y⟩
  let f := fun k : ℕ => mark t (x⁻¹ * p^k * b * x)
  have aux (n : ℕ) : ((step cs t i * step cs t j)^n) (x,y) =
      ((a*b)^n * x, y + ∑ k ∈ Finset.range (2*n), f k) := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      rw [pow_succ']
      change step cs t i (step cs t j (((step cs t i * step cs t j)^n) (x,y))) = _
      rw [ih, show 2*n.succ = 2*n+1+1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, pow_succ']
      have hi : (a*b)⁻¹ = p := by simp [a,b,p]
      have hb : b⁻¹ = b := cs.inv_simple j
      have e₁ : ((a*b)^n * x)⁻¹ * b * ((a*b)^n * x) = x⁻¹ * p^(2*n) * b * x := by
        rw [mul_inv_rev, ← inv_pow, hi, mul_assoc _ b, ← mul_assoc b, he, two_mul, pow_add]
        simp only [mul_assoc]
      have e₂ : (b * ((a*b)^n * x))⁻¹ * a * (b * ((a*b)^n * x)) = x⁻¹ * p^(2*n+1) * b * x := by
        rw [mul_inv_rev, hb, mul_inv_rev, ← inv_pow, hi, ← mul_assoc b ((a*b)^n), he,
          two_mul, pow_succ, pow_add]
        rw [← mul_assoc, ← mul_assoc, mul_assoc (x⁻¹ * p^n) b a]
        change x⁻¹ * p^n * p * p^n * b * x = _
        rw [mul_assoc (x⁻¹ * p^n), ← pow_succ', pow_succ]
        simp only [mul_assoc]
      simp only [step, show cs.simple i = a from rfl, show cs.simple j = b from rfl,
        e₁, e₂, f, add_assoc, mul_assoc]
  rw [aux, show (a*b)^M i j = 1 from cs.simple_mul_simple_pow i j, one_mul,
    two_mul, Finset.sum_range_add]
  have per (k : ℕ) : f (M i j + k) = f k := by simp [f,pow_add,hp]
  simp only [per, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
  rfl

def flag (x t : Q) := ((cs.lift ⟨step cs t, liftable cs t⟩ x) (1,0)).2

lemma fst (x t : Q) : ((cs.lift ⟨step cs t, liftable cs t⟩ x) (1,0)).1 = x := by
  induction x using cs.simple_induction_left with
  | one => rw [map_one]; rfl
  | mul_simple_left w i ih =>
    rw [map_mul, cs.lift_apply_simple]
    exact congrArg (cs.simple i * ·) ih

lemma flip (i : S) (x t : Q) :
    flag cs (cs.simple i * x) t = flag cs x t + mark t (x⁻¹ * cs.simple i * x) := by
  unfold flag
  rw [map_mul, cs.lift_apply_simple]
  change _ + mark t (((cs.lift ⟨step cs t, liftable cs t⟩ x) (1,0)).1⁻¹ * _ * _) = _
  rw [fst]

lemma del (l : List S) (t : Q) (h : flag cs (cs.wordProd l) t ≠ 0) :
    ∃ a : List S, a.Sublist l ∧ a.length < l.length ∧ cs.wordProd a = cs.wordProd l * t := by
  induction l with
  | nil => simp [flag] at h; exact (h rfl).elim
  | cons i l ih =>
    rw [cs.wordProd_cons, flip] at h
    rw [cs.wordProd_cons]
    by_cases e : (cs.wordProd l)⁻¹ * cs.simple i * cs.wordProd l = t
    · refine ⟨l, List.sublist_cons_self _ _, by simp, ?_⟩
      rw [← e, ← mul_assoc, ← mul_assoc]
      simp
    · simp [mark,e] at h
      obtain ⟨a,ha,hl,he⟩ := ih h
      exact ⟨i::a, ha.cons_cons i, by simpa, by rw [cs.wordProd_cons, he, mul_assoc]⟩

lemma fresh (i : S) (l : List S) (h : cs.IsReduced (i::l)) :
    flag cs (cs.wordProd l) ((cs.wordProd l)⁻¹ * cs.simple i * cs.wordProd l) = 0 := by
  by_contra hn
  obtain ⟨a,_,hl,e⟩ := del cs l _ hn
  simp only [← mul_assoc, mul_inv_cancel, one_mul] at e
  have hh := h.eq
  rw [cs.wordProd_cons, ← e, List.length_cons] at hh
  have := cs.length_wordProd_le a
  omega

lemma reduceWord (l : List S) :
    ∃ a : List S, a.Sublist l ∧ cs.IsReduced a ∧ cs.wordProd a = cs.wordProd l := by
  induction l with
  | nil => exact ⟨[], .refl _, by change cs.length (cs.wordProd []) = 0; simp, rfl⟩
  | cons i l ih =>
    obtain ⟨a,ha,hr,e⟩ := ih
    rw [cs.wordProd_cons, ← e]
    by_cases h : cs.IsReduced (i::a)
    · exact ⟨_,ha.cons_cons i,h,cs.wordProd_cons i a⟩
    let x := cs.wordProd a
    let t := x⁻¹ * cs.simple i * x
    have hn : flag cs x t ≠ 0 := by
      intro hz
      obtain ⟨b,hb,eb⟩ := cs.exists_isReduced (cs.simple i * x)
      have hf : flag cs (cs.wordProd b) t ≠ 0 := by
        rw [← eb, flip, hz]
        simp [mark,t]
      obtain ⟨c,_,hc,ec⟩ := del cs b t hf
      rw [← eb] at ec
      have ex : cs.wordProd c = x := by
        rw [ec]
        unfold t
        rw [← mul_assoc, ← mul_assoc]
        simp
      have le := cs.length_wordProd_le c
      rw [ex] at le
      have he := hb.eq
      rw [← eb] at he
      apply h
      change cs.length (cs.wordProd (i::a)) = (i::a).length
      rw [cs.wordProd_cons, List.length_cons, ← hr.eq]
      change cs.length (cs.simple i * x) = cs.length x + 1
      have := cs.length_simple_mul x i
      omega
    obtain ⟨c,hc,hl,ec⟩ := del cs a t hn
    have eq : cs.wordProd c = cs.simple i * cs.wordProd a := by
      rw [ec]
      simp [t,x,← mul_assoc]
    refine ⟨c,(hc.trans ha).cons i,?_,eq⟩
    change cs.length (cs.wordProd c) = c.length
    have := cs.length_wordProd_le c
    have hl' := cs.length_simple_mul (cs.wordProd a) i
    rw [← eq,hr.eq] at hl'
    omega

lemma transfer {a b : List S} (hb : cs.IsReduced b) (ha : a.Sublist b)
    (P : Q → Prop) (hp : P (cs.wordProd b))
    (hc : ∀ x t, P x → flag cs x t ≠ 0 → P (x*t)) : P (cs.wordProd a) := by
  induction ha generalizing P with
  | slnil => exact hp
  | @cons l m i h ih =>
    rw [cs.wordProd_cons] at hp
    apply ih (hb.drop 1) P _ hc
    have hf := fresh cs i m hb
    have hh := hc _ ((cs.wordProd m)⁻¹ * cs.simple i * cs.wordProd m) hp
      (by rw [flip,hf]; simp [mark])
    simpa [← mul_assoc] using hh
  | @cons_cons l m i h ih =>
    rw [cs.wordProd_cons] at hp ⊢
    have hf := fresh cs i m hb
    have hh := hc _ ((cs.wordProd m)⁻¹ * cs.simple i * cs.wordProd m) hp
      (by rw [flip,hf]; simp [mark])
    refine (ih (hb.drop 1) (fun x => P x ∧ P (cs.simple i * x))
      ⟨by simpa [← mul_assoc] using hh, hp⟩ ?_).2
    rintro x t ⟨hx,hs⟩ ht
    refine ⟨hc x t hx ht,?_⟩
    by_cases e : x⁻¹ * cs.simple i * x = t
    · rw [← e, ← mul_assoc, ← mul_assoc]
      simpa using hx
    · rw [← mul_assoc]
      exact hc _ _ hs (by simpa [flip,mark,e] using ht)

lemma interval (w : List S) (hw : cs.IsReduced w) (x : Q) :
    BruhatLE cs x (cs.wordProd w) ↔ x ∈ labels cs w := by
  simp only [labels,List.mem_map,List.mem_sublists]
  constructor
  · rintro ⟨a,b,_,hb,rfl,e,h⟩
    apply transfer cs hb h (fun y => ∃ c : List S, c.Sublist w ∧ cs.wordProd c = y)
    · exact ⟨w,.refl _,e.symm⟩
    · rintro _ t ⟨c,hc,rfl⟩ ht
      obtain ⟨d,hd,_,ed⟩ := del cs c t ht
      exact ⟨d,hd.trans hc,ed⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨b,hb,rb,eb⟩ := reduceWord cs a
    exact ⟨b,w,rb,hw,eb,rfl,hb.trans h⟩

open DoubleCoset
variable {G : Type} [Group G] {I K : Subgroup G}

lemma projCell (hIK : I ≤ K) {q : G ⧸ I} {x : G} (hq : q ∈ cell I x) (y : G) :
    projection hIK q ∈ cell K y ↔ doubleCoset x K K = doubleCoset y K K := by
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_doubleCoset.mp hz
  have he : doubleCoset (u*x*v) K K = doubleCoset x K K :=
    doubleCoset_eq_of_mem (mem_doubleCoset.mpr ⟨u,hIK hu,v,hIK hv,rfl⟩)
  rw [← he]
  change ((u*x*v : G) : G ⧸ K) ∈ cell K y ↔ _
  constructor
  · rintro ⟨z,hz,e⟩
    rw [← doubleCoset_eq_of_mem hz]
    apply doubleCoset_eq_of_mem
    exact mem_doubleCoset.mpr ⟨1,K.one_mem,z⁻¹*(u*x*v),QuotientGroup.eq.mp e,by group⟩
  · intro h
    exact ⟨_,h ▸ mem_doubleCoset_self K K (u*x*v),rfl⟩

end
end OMA_Helpers

open OMA_Helpers DoubleCoset SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_131171.main := by
  intro G _ L W _ _ _ S M ρ cs I K N hIK π r hr hker hK D hD hCartan top lam hLam hClosure word hred hword
  have hi (x) : BruhatLE cs x (inl lam) ↔ x ∈ labels cs word := by
    rw [← hword]
    exact interval cs word hred x
  refine ⟨Set.ext hi, ?_⟩
  let C := fun w => doubleCoset (r w : G) K K
  have orbit (w : SemidirectProduct L W ρ) (μ : L) (v : W) (e : w.left = ρ v μ) :
      C w = C (inl μ) := by
    let a := r (inr v)
    let b := r (inr (v⁻¹ * w.right))
    let z := a * r (inl μ) * b
    have hz : π z = w := by
      simp only [z,a,b,map_mul,hr]
      ext <;> simp [e]
    have hk : (↑(r w * z⁻¹) : G) ∈ K :=
      hIK (hker (show r w * z⁻¹ ∈ π.ker by rw [MonoidHom.mem_ker,map_mul,hr,map_inv,hz,mul_inv_cancel]))
    apply doubleCoset_eq_of_mem
    refine mem_doubleCoset.mpr ⟨_,K.mul_mem hk (hK v),_,hK (v⁻¹ * w.right),?_⟩
    simp only [z,a,b,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have test (w : SemidirectProduct L W ρ) :
      C w = C (inl lam) ↔ ∃ v : W, w.left = ρ v lam := by
    constructor
    · intro h
      obtain ⟨μ,hμ,v,e⟩ := hD w.left
      have eq : μ = lam := hCartan hμ hLam ((orbit w μ v e).symm.trans h)
      exact ⟨v,eq ▸ e⟩
    · rintro ⟨v,e⟩
      exact orbit w lam v e
  rw [hClosure]
  ext q
  constructor
  · rintro ⟨⟨w,hw,hq⟩,hp⟩
    exact ⟨w,(hi w).mp hw,(test w).mp ((projCell hIK hq _).mp hp),hq⟩
  · rintro ⟨w,hw,ho,hq⟩
    exact ⟨⟨w,(hi w).mpr hw,hq⟩,(projCell hIK hq _).mpr ((test w).mpr ho)⟩
