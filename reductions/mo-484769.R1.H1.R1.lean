import OMAReductions.R_mo_484769_R1

-- Reduction mo-484769.R1.H1.R1 of step mo-484769.R1.H1
-- Credit: @minimumnz

namespace OMA.R_mo_484769_R1_H1_R1
open OMA.R_mo_484769_R1 OMA.S_mo_484769 Finset Polynomial

lemma glue (A B : Finset ℕ) (ne : A.Nonempty)
    (pa : ∀ a ∈ A, 0 < a) (pb : ∀ b ∈ B, 0 < b)
    (ca : ∀ a ∈ A, ∀ b ∈ A, a < b → f b = f a + f (b-a))
    (cb : ∀ a ∈ B, ∀ b ∈ B, a < b → f b = f a + f (b-a))
    (cross : ∀ a ∈ A, ∀ b ∈ B, f (a+b) = f a + f b) :
    ∃ C : Finset ℕ, C.card = A.card+B.card ∧ (∀ a ∈ C, 0 < a) ∧
      ∀ a ∈ C, ∀ b ∈ C, a < b → f b = f a + f (b-a) := by
  classical
  let M := A.max' ne
  have hm : M ∈ A := max'_mem _ _
  have pm : 0 < M := pa _ hm
  have ma : ∀ a ∈ A, a ≤ M := fun a h => le_max' _ _ h
  let L := (A.erase M).image fun a => M-a
  let R := B.image fun b => M+b
  have hl : ∀ x ∈ L, ∃ a ∈ A, a < M ∧ x = M-a := by
    intro x hx
    obtain ⟨a,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,ha⟩ := mem_erase.mp h
    exact ⟨a,ha,lt_of_le_of_ne (ma a ha) hn,rfl⟩
  have lo : ∀ x ∈ L, 0 < x ∧ x < M := by
    intro x hx
    obtain ⟨a,ha,lt,rfl⟩ := hl x hx
    have := pa a ha
    omega
  have hi : ∀ x ∈ R, M < x := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact Nat.lt_add_of_pos_right (pb _ hb)
  have dl : Disjoint L R := disjoint_left.mpr fun x h k => (hi x k).not_ge (lo x h).2.le
  have ml : M ∉ L ∪ R := by
    intro h
    rcases mem_union.mp h with h|h
    · exact lt_irrefl _ (lo M h).2
    · exact lt_irrefl _ (hi M h)
  refine ⟨insert M (L ∪ R),?_,?_,?_⟩
  · have lcard : L.card = A.card-1 := by
      unfold L
      rw [card_image_of_injOn, card_erase_of_mem hm]
      intro x hx y hy hxy
      have := ma x (mem_erase.mp hx).2
      have := ma y (mem_erase.mp hy).2
      dsimp at hxy
      omega
    have rcard : R.card = B.card := card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    rw [card_insert_of_notMem ml, card_union_of_disjoint dl, lcard, rcard]
    have := card_pos.mpr ne
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact pm
    rcases mem_union.mp h with h|h
    · exact (lo x h).1
    · exact pm.trans (hi x h)
  intro x hx y hy hxy
  simp only [mem_insert,mem_union] at hx hy
  rcases hx with rfl|hx|hx
  · rcases hy with rfl|hy|hy
    · exact (lt_irrefl _ hxy).elim
    · exact (hxy.not_ge (lo _ hy).2.le).elim
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rw [Nat.add_sub_cancel_left,cross _ hm b hb]
  · obtain ⟨a,ha,am,rfl⟩ := hl x hx
    have h1 := ca a ha M hm am
    rcases hy with rfl|hy|hy
    · rw [Nat.sub_sub_self am.le, add_comm]
      exact h1
    · obtain ⟨b,hb,bm,rfl⟩ := hl y hy
      have h2 := ca b hb M hm bm
      have h3 := ca b hb a ha (by omega)
      rw [show M-b-(M-a) = a-b by omega]
      linear_combination h1 - h2 + h3
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rw [show M+b-(M-a) = a+b by omega,cross _ hm b hb,cross _ ha b hb,h1]
      ring
  · have mx := hi x hx
    rcases hy with rfl|hy|hy
    · omega
    · have := lo y hy
      omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rw [Nat.add_sub_add_left, cross _ hm b hb,cross _ hm a ha,cb _ ha _ hb (by omega),add_assoc]

lemma inverse_pair {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (eq : b*u=a*v) (lt : u<v)
    (c : a < b → f b=f a+f (b-a)) : f v=f u+f (v-u) := by
  have ab : a < b := Nat.lt_of_mul_lt_mul_right (by rw [eq]; exact Nat.mul_lt_mul_of_pos_left lt ha : a*u < b*u)
  have nz : f a ≠ 0 := by
    intro h
    have := (eval_deriv_props a ha).1
    rw [h,eval_zero] at this
    exact (by exact_mod_cast ha.ne' : (a:ℤ) ≠ 0) this.symm
  have e : a*(v-u)=(b-a)*u := by rw [Nat.mul_sub,←eq,Nat.sub_mul]
  apply mul_left_cancel₀ nz (a := f a)
  rw [mul_add, ← f_mul ha hv,←eq, f_mul hb hu, c ab,
    ← f_mul ha (Nat.sub_pos_of_lt lt),e,f_mul (Nat.sub_pos_of_lt ab) hu, add_mul]

lemma double_set (A : Finset ℕ) (ne : A.Nonempty)
    (p : ∀ a ∈ A, 0 < a) (c : ∀ a ∈ A, ∀ b ∈ A, a < b → f b=f a+f (b-a))
    (T : ℕ) (pt : 0 < T)
    (test : ∀ a ∈ A, ∀ b ∈ A, f (1+T*a*b) = 1+f (T*a*b)) :
    ∃ C : Finset ℕ, C.card = A.card+A.card ∧ (∀ a ∈ C, 0 < a) ∧
      ∀ a ∈ C, ∀ b ∈ C, a < b → f b = f a + f (b-a) := by
  classical
  let D := ∏ a ∈ A, a
  let u (a : ℕ) := D/a
  have pd : 0 < D := prod_pos p
  have e (a : ℕ) (ha : a ∈ A) : a*u a = D := Nat.mul_div_cancel' (dvd_prod_of_mem _ ha)
  have pu (a : ℕ) (ha : a ∈ A) : 0 < u a := Nat.pos_of_mul_pos_left ((e a ha).symm ▸ pd)
  have inj : Set.InjOn u ↑A := by
    intro a ha b hb eq
    apply Nat.eq_of_mul_eq_mul_right (pu a ha)
    rw [e _ ha,eq,e _ hb]
  let v (a : ℕ) := D*T*a
  have pv (a : ℕ) (ha : a ∈ A) : 0 < v a := Nat.mul_pos (by positivity) (p a ha)
  have inj' : Function.Injective v := fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < D*T) eq
  have card : A.card+A.card = (A.image u).card+(A.image v).card := by
    rw [card_image_of_injOn inj,card_image_of_injective _ inj']
  rw [card]
  apply glue _ _ (ne.image u)
  · exact forall_mem_image.mpr pu
  · exact forall_mem_image.mpr pv
  · intro x hx y hy lt
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact inverse_pair (p _ ha) (p _ hb) (pu _ hb) (pu _ ha)
      ((e b hb).trans (e a ha).symm) lt (c _ ha _ hb)
  · intro x hx y hy lt
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    unfold v at *
    have dt : 0 < D*T := by positivity
    have ab : a < b := Nat.lt_of_mul_lt_mul_left lt
    rw [← Nat.mul_sub, f_mul dt (p _ hb),f_mul dt (p _ ha),
      f_mul dt (Nat.sub_pos_of_lt ab),c _ ha _ hb ab,mul_add]
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have eq : v b = u a*(T*a*b) := by
    calc v b = (a*u a)*T*b := by rw [e a ha]
         _ = _ := by ring
  have h : 0 < T*a*b := Nat.mul_pos (Nat.mul_pos pt (p _ ha)) (p _ hb)
  rw [eq,show u a+u a*(T*a*b)=u a*(1+T*a*b) by ring,f_mul (pu _ ha) (by omega),
    test _ ha _ hb, f_mul (pu _ ha) h,mul_add,mul_one]

/- Double a compatible set by gluing a reversed reciprocal copy to a
scaled copy. Only the unordered products of two entries need testing.
For instance, A = {1,3,7} and T = 10 give {14,18,21,231,651,1491}.
The product test at 3,3 uses the composite number 91.

The first step has 300 pair identities instead of 1225. The second
is a uniform one-parameter extension problem. A sufficient condition
for that step is simultaneous primality of the distinct forms
1 + T*a*b for some T > 1. They have no fixed prime obstruction since
they are all 1 at zero. No prime tuples conjecture is assumed here. -/

def H1 : Prop := ∃ A : Finset ℕ, A.card = 25 ∧ (∀ a ∈ A, 0 < a) ∧
    ∀ a ∈ A, ∀ b ∈ A, a < b → f b=f a+f (b-a)

def H2 : Prop := ∀ A : Finset ℕ, A.card = 25 → (∀ a ∈ A, 0 < a) →
    (∀ a ∈ A, ∀ b ∈ A, a < b → f b=f a+f (b-a)) →
    ∃ T : ℕ, 0 < T ∧ ∀ a ∈ A, ∀ b ∈ A, a ≤ b → f (1+T*a*b)=1+f (T*a*b)

theorem main : H1 → H2 → OMA.R_mo_484769_R1.H1 := by
  rintro ⟨A,ha,p,c⟩ h
  obtain ⟨T,t,g⟩ := h A ha p c
  have ne : A.Nonempty := card_pos.mp (by omega)
  have allprod : ∀ a ∈ A, ∀ b ∈ A, f (1+T*a*b)=1+f (T*a*b) := by
    intro a x b y
    rcases le_total a b with l|l
    · exact g a x b y l
    rw [mul_right_comm T a b]
    exact g b y a x l
  obtain ⟨C,s,m,k⟩ := double_set A ne p c T t allprod
  have z : C.card = 50 := by omega
  exact ⟨C.orderEmbOfFin z, (C.orderEmbOfFin z).strictMono,
    fun i => m _ (C.orderEmbOfFin_mem z i),
    fun i j lt => k _ (C.orderEmbOfFin_mem z i) _ (C.orderEmbOfFin_mem z j)
      ((C.orderEmbOfFin z).strictMono lt)⟩

end OMA.R_mo_484769_R1_H1_R1
