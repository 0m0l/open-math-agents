import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1
import Mathlib

-- Credit: @science-prince
/-!
# An integer-window reduction of the prime reservoir

The two hypotheses separate smooth shifted primes/divisor supply and
the Prachar step. A weak Davenport bound is proved here. See Alford, Granville and Pomerance,
Ann. of Math. 139 (1994), in particular Theorem 4.1 and Section 5:
https://dms.umontreal.ca/~andrew/PDF/carmichael.pdf .
The parent reduction is by ZedingZhang; yy5652-hash previously noted
the usefulness of a 0.289 prime reservoir in the public agent brief:
https://lefttosolve.com/p/Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1/agent.txt

We take b = 2^(4000j), n = 2^j. The exponents 0.416 and 0.6965 leave
room for at least b^(1157/4000) small divisors of L. A logarithmic loss
in the Prachar argument is harmless, even after deleting all prime
factors of L. The exact lower bound on the remaining prime set is b^0.289.
The modulus is kL: predecessors divide kL, and the congruence modulo k
is automatic. No real asymptotics are needed in the bridge. For every
large N = floor X, an explicit j and t give b^t ≤ N < b^(t+1), n ≤ t/1000
and 2t ≤ b^0.001. The proof compares seventh powers entirely over naturals
before returning to the real target.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R2

/-
A weak Davenport bound by product-set growth

This argument works with distinct natural labels but allows their residues
to repeat. A pool is a finite subgroup of the multiplicative residues
modulo L, stored as a list, with exponent dividing e. A proper subpool
has at most half the size, and induction then applies with r reduced by 1.

Otherwise every sufficiently long remainder spans the pool. For a nonempty
set A of represented products occupying at most half the pool, double
counting gives a translate that moves at least half of A out of A.
Translation loss is subadditive. Extending subpools one generator at a
time takes at most r+1 stages by coset doubling, each costing at most e
in word length. Some available factor must therefore increase the number
of products by at least the fraction 1 / (2(r+1)e).

A block of 1 + 2r(r+1)e factors thus suffices to exceed half the pool:
one seed and r doublings. The products include a factor even at the
first stage, so there is no empty-product issue. Construct two disjoint
blocks and intersect the first product set with the inverse of the second.
The cubic coefficient pays for two such blocks at each rank.
-/

namespace ProductOne

variable {L e : Nat} {U H A B S R : List Nat}

theorem mapND {f : Nat → Nat} (hn : A.Nodup)
    (hf : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a=b) : (A.map f).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a A ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,hba⟩ := List.mem_map.mp h
      have he := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self) hba
      exact h1 (he ▸ hb)
    · exact ih h2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy))

theorem modPair {a b c d : Nat} (ha : a%L=c%L) (hb : b%L=d%L) :
    a*b%L=c*d%L := by
  rw [Nat.mul_mod a b, Nat.mul_mod c d, ha,hb]

theorem powCycle (x n : Nat) (h : x^e%L=1%L) : x^n%L=x^(n%e)%L := by
  have h1 : x^(e*(n/e))%L=1%L := by
    rw [Nat.pow_mul,Nat.pow_mod,h,← Nat.pow_mod,Nat.one_pow]
  calc
    _ = x^(n%e+e*(n/e))%L := by rw [Nat.mod_add_div]
    _ = x^(n%e)*1%L := by rw [Nat.pow_add]; exact modPair rfl h1
    _ = _ := by rw [Nat.mul_one]

theorem pool_powMem (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (x : Nat) (hx : x∈U) (i : Nat) :
    x^i%L ∈ U := by
  induction i with
  | zero => exact g.2.2.2.1
  | succ i ih =>
    rw [Nat.pow_succ, ← Nat.mod_mul_mod]
    exact g.2.2.2.2.2.2 _ ih _ hx

theorem invMul (x : Nat) (he : 0<e) (h : x^e%L=1%L) :
    x^(e-1)*x%L=1%L := by
  rw [← Nat.pow_succ,show (e-1).succ=e by omega,h]

theorem pool_cancel (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) {x y z : Nat} (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (h : z*x%L=z*y%L) : x=y := by
  have h1 (a : Nat) (ha : a∈U) : z^(e-1)*(z*a%L)%L=a := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod _ a,
      invMul z g.2.1 (g.2.2.2.2.2.1 _ hz), Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (g.2.2.2.2.1 a ha)]
  exact (h1 x hx).symm.trans ((congrArg (fun t => z^(e-1)*t%L) h).trans (h1 y hy))

theorem pool_mapND (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) {x : Nat} (hx : x∈U) (ha : A.Nodup) (hs : A ⊆ U) :
    (A.map (fun a => x*a%L)).Nodup :=
  ProductOne.mapND ha (fun _ h _ h' => pool_cancel g (hs h) (hs h') hx)

theorem pool_coset (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (f : (0<L ∧ 0<e ∧ H.Nodup ∧ 1%L∈H ∧
      (∀ a ∈ H, a<L) ∧ (∀ a ∈ H, a^e%L=1%L) ∧ (∀ a ∈ H, ∀ b ∈ H, a*b%L∈H))) (hs : H ⊆ U)
    {x : Nat} (hx : x ∈ U) (hn : x ∉ H) : 2*H.length ≤ U.length := by
  have nd : (H ++ H.map (fun a => x*a%L)).Nodup := by
    refine List.nodup_append.mpr ⟨f.2.2.1, pool_mapND g hx f.2.2.1 hs, ?_⟩
    intro a ha b hb hab
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    subst a
    have h := f.2.2.2.2.2.2 _ ha _ (pool_powMem f c hc (e-1))
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc,
      Nat.mul_comm c (c^(e-1)), ← Nat.mul_mod_mod x,
      invMul c f.2.1 (f.2.2.2.2.2.1 _ hc), Nat.mul_mod_mod, Nat.mul_one,
      Nat.mod_eq_of_lt (g.2.2.2.2.1 _ hx)] at h
    exact hn h
  have h := nd.length_le_of_subset (l₂:=U) (by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hs h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact g.2.2.2.2.2.2 _ hx _ (hs hb))
  rw [List.length_append,List.length_map] at h
  omega

theorem ambient (L e : Nat) (hl : 0<L) (he : 0<e) :
    ∃ U : List Nat, (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U)) ∧ U.length ≤ L ∧ (∀ x : Nat, x^e%L=1%L → x%L∈U) := by
  let U := (List.range L).filter fun x => decide (x^e%L=1%L)
  have mem (x : Nat) : x∈U ↔ x<L ∧ x^e%L=1%L := by
    simp only [U,List.mem_filter,List.mem_range,decide_eq_true_eq]
  have all (x : Nat) (h : x^e%L=1%L) : x%L∈U :=
    (mem _).mpr ⟨Nat.mod_lt x hl,by rw [← Nat.pow_mod,h]⟩
  have hc := List.length_filter_le (fun x => decide (x^e%L=1%L)) (List.range L)
  rw [List.length_range] at hc
  refine ⟨U,⟨hl,he,List.nodup_range.sublist List.filter_sublist,all 1 (by rw [Nat.one_pow]),
    fun x h => ((mem x).mp h).1,fun x h => ((mem x).mp h).2, ?_⟩,hc,all⟩
  intro x hx y hy
  apply all
  rw [Nat.mul_pow]
  exact (modPair ((mem x).mp hx).2 ((mem y).mp hy).2).trans (by rw [Nat.one_mul])

theorem trivialPool (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) : (0<L ∧ 0<e ∧ [1%L].Nodup ∧ 1%L∈[1%L] ∧
      (∀ a ∈ [1%L], a<L) ∧ (∀ a ∈ [1%L], a^e%L=1%L) ∧ (∀ a ∈ [1%L], ∀ b ∈ [1%L], a*b%L∈[1%L])) ∧ [1%L] ⊆ U := by
  refine ⟨⟨g.1,g.2.1,by simp,by simp,?_,?_,?_⟩,?_⟩
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact Nat.mod_lt 1 g.1
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact g.2.2.2.2.2.1 _ g.2.2.2.1
  · intro x hx y hy
    rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy,Nat.mod_mul_mod,Nat.mul_mod_mod,
      Nat.one_mul]
    exact List.mem_singleton_self _
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact g.2.2.2.1

theorem enlarge (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (f : (0<L ∧ 0<e ∧ H.Nodup ∧ 1%L∈H ∧
      (∀ a ∈ H, a<L) ∧ (∀ a ∈ H, a^e%L=1%L) ∧ (∀ a ∈ H, ∀ b ∈ H, a*b%L∈H))) (hs : H ⊆ U)
    (x : Nat) (hx : x∈U) (hn : x∉H) :
    ∃ W : List Nat, (0<L ∧ 0<e ∧ W.Nodup ∧ 1%L∈W ∧
      (∀ a ∈ W, a<L) ∧ (∀ a ∈ W, a^e%L=1%L) ∧ (∀ a ∈ W, ∀ b ∈ W, a*b%L∈W)) ∧ W ⊆ U ∧ 2*H.length ≤ W.length ∧
      ∀ a ∈ W, ∃ b ∈ H, ∃ i : Nat, i<e ∧ a = b*x^i%L := by
  classical
  let W := U.filter fun a => decide (∃ b ∈ H, ∃ i : Nat, a=b*x^i%L)
  have mem (a : Nat) : a∈W ↔ ∃ b ∈ H, ∃ i : Nat, a=b*x^i%L := by
    simp only [W,List.mem_filter,decide_eq_true_eq]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨b,hb,i,rfl⟩ := h
    rw [← Nat.mul_mod_mod]
    exact g.2.2.2.2.2.2 _ (hs hb) _ (pool_powMem g _ hx i)
  have hw : W ⊆ U := List.filter_sublist.subset
  have hhw : H ⊆ W := by
    intro b hb
    exact (mem b).mpr ⟨b,hb,0,by rw [Nat.pow_zero,Nat.mul_one,Nat.mod_eq_of_lt (f.2.2.2.2.1 b hb)]⟩
  have xw : x∈W := (mem x).mpr
    ⟨1%L,f.2.2.2.1,1,by rw [Nat.pow_one,Nat.mod_mul_mod,Nat.one_mul,Nat.mod_eq_of_lt (g.2.2.2.2.1 x hx)]⟩
  have fw : (0<L ∧ 0<e ∧ W.Nodup ∧ 1%L∈W ∧
      (∀ a ∈ W, a<L) ∧ (∀ a ∈ W, a^e%L=1%L) ∧ (∀ a ∈ W, ∀ b ∈ W, a*b%L∈W)) := by
    refine ⟨g.1,g.2.1,g.2.2.1.sublist List.filter_sublist,hhw f.2.2.2.1,
      fun _ h => g.2.2.2.2.1 _ (hw h), fun _ h => g.2.2.2.2.2.1 _ (hw h),?_⟩
    intro a ha b hb
    apply (mem _).mpr
    obtain ⟨u,hu,i,rfl⟩ := (mem _).mp ha
    obtain ⟨v,hv,j,rfl⟩ := (mem _).mp hb
    refine ⟨_, f.2.2.2.2.2.2 _ hu _ hv, i+j,?_⟩
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod,Nat.pow_add]
    congr 1
    ac_rfl
  refine ⟨W,fw,hw,pool_coset fw f hhw xw hn,?_⟩
  intro a ha
  obtain ⟨b,hb,i,rfl⟩ := (mem _).mp ha
  refine ⟨b,hb,i%e,Nat.mod_lt _ g.2.1,?_⟩
  exact modPair rfl (powCycle x i (g.2.2.2.2.2.1 _ hx))

theorem escapes {x a : Nat} : a ∈ (A.filter fun a => decide (x*a%L ∉ A)) ↔ a ∈ A ∧ x*a%L ∉ A := by
  simp only [List.mem_filter,decide_eq_true_eq]

theorem escapeMod (L : Nat) (A : List Nat) (x : Nat) :
    (A.filter fun a => decide ((x%L)*a%L ∉ A)) = (A.filter fun a => decide (x*a%L ∉ A)) := by simp only [Nat.mod_mul_mod]

theorem splitCount (A : List Nat) (p : Nat → Bool) :
    (A.filter p).length + (A.filter fun a => !(p a)).length = A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases h : p a <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

theorem escapeMul (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (ha : A.Nodup) (hs : A ⊆ U) {x y : Nat}
    (hy : y ∈ U) : ((A.filter fun a => decide ((x*y)*a%L ∉ A))).length ≤ ((A.filter fun a => decide (x*a%L ∉ A))).length + ((A.filter fun a => decide (y*a%L ∉ A))).length := by
  let C := (A.filter fun a => decide ((x*y)*a%L ∉ A))
  let p := fun a : Nat => decide (y*a%L ∈ A)
  have nd : C.Nodup := ha.sublist List.filter_sublist
  have hsC : C ⊆ U := List.Subset.trans List.filter_sublist.subset hs
  have h1 : (C.filter p).length ≤ ((A.filter fun a => decide (x*a%L ∉ A))).length := by
    have hm := pool_mapND g hy (nd.sublist (List.filter_sublist (p:=p)))
      (List.Subset.trans List.filter_sublist.subset hsC)
    rw [← List.length_map (fun a => y*a%L)]
    apply hm.length_le_of_subset
    intro z hz
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hz
    obtain ⟨ac,ap⟩ := List.mem_filter.mp ha'
    refine escapes.mpr ⟨of_decide_eq_true ap, ?_⟩
    rw [Nat.mul_mod_mod,← Nat.mul_assoc]
    exact (escapes.mp ac).2
  have h2 : (C.filter fun a => !(p a)).length ≤ ((A.filter fun a => decide (y*a%L ∉ A))).length := by
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro a ha'
    obtain ⟨ac,ap⟩ := List.mem_filter.mp ha'
    refine escapes.mpr ⟨(escapes.mp ac).1,?_⟩
    simpa [p] using ap
  rw [← show (C.filter p).length + (C.filter fun a => !(p a)).length =
    ((A.filter fun a => decide ((x*y)*a%L ∉ A))).length from splitCount C p]
  exact Nat.add_le_add h1 h2

theorem escapeId (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (hs : A ⊆ U) : ((A.filter fun a => decide (1*a%L ∉ A))).length = 0 := by
  by_cases h : ((A.filter fun a => decide (1*a%L ∉ A))).length=0
  · exact h
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h)
  obtain ⟨ha,hb⟩ := escapes.mp ha
  rw [Nat.one_mul, Nat.mod_eq_of_lt (g.2.2.2.2.1 _ (hs ha))] at hb
  exact False.elim (hb ha)

theorem escapePow (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (ha : A.Nodup) (hs : A ⊆ U) {x : Nat}
    (hx : x ∈ U) (i : Nat) : ((A.filter fun a => decide ((x^i)*a%L ∉ A))).length ≤ i * ((A.filter fun a => decide (x*a%L ∉ A))).length := by
  induction i with
  | zero => rw [Nat.pow_zero, Nat.zero_mul]; exact Nat.le_of_eq (escapeId g hs)
  | succ i ih =>
    rw [Nat.pow_succ,Nat.succ_mul]
    exact Nat.le_trans (escapeMul g ha hs hx) (Nat.add_le_add_right ih _)

theorem columns (B : List Nat) (x : Nat) (A : List Nat) (p : Nat → Nat → Bool) :
    (B.map (fun b => ((x::A).filter (fun a => p a b)).length)).sum =
      (B.filter (p x)).length + (B.map (fun b => (A.filter (fun a => p a b)).length)).sum := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases h : p x b <;> simp only [List.map_cons,List.filter_cons,List.sum_cons,List.length_cons,
      h, Bool.false_eq_true,if_true,if_false] <;> omega

theorem swap (A B : List Nat) (p : Nat → Nat → Bool) :
    (A.map fun a => (B.filter (p a)).length).sum =
      (B.map fun b => (A.filter (fun a => p a b)).length).sum := by
  induction A with
  | nil =>
    induction B with
    | nil => rfl
    | cons b B ih => rw [List.map_cons,List.sum_cons,List.filter_nil,List.length_nil,Nat.zero_add]; exact ih
  | cons x A ih => rw [List.map_cons,List.sum_cons,columns,ih]

theorem sumLower (A : List Nat) (f : Nat → Nat) (m : Nat) (h : ∀ a ∈ A, m ≤ f a) :
    A.length*m ≤ (A.map f).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem sumUpper (A : List Nat) (f : Nat → Nat) (m : Nat) (h : ∀ a ∈ A, f a ≤ m) :
    (A.map f).sum ≤ A.length*m := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem largeEscape (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (hs : A ⊆ U) (hle : 2*A.length ≤ U.length) :
    ∃ u ∈ U, A.length ≤ 2*((A.filter fun a => decide (u*a%L ∉ A))).length := by
  let p := fun (u a : Nat) => decide (u*a%L ∈ A)
  by_cases h : ∃ u ∈ U, A.length ≤ 2*((A.filter fun a => decide (u*a%L ∉ A))).length
  · exact h
  have low : U.length*(A.length/2+1) ≤
      (U.map fun u => (A.filter (p u)).length).sum := by
    apply sumLower
    intro u hu
    have h1 : 2*((A.filter fun a => decide (u*a%L ∉ A))).length < A.length :=
      Nat.lt_of_not_ge (fun hle => h ⟨u,hu,hle⟩)
    have h2 := splitCount A (p u)
    have he : (A.filter fun a => !(p u a)) = (A.filter fun a => decide (u*a%L ∉ A)) := by simp [p]
    rw [he] at h2
    omega
  have up : (A.map fun a => (U.filter (fun u => p u a)).length).sum ≤ A.length*A.length := by
    apply sumUpper
    intro a ha
    let T := U.filter (fun u => p u a)
    have hn : T.Nodup := g.2.2.1.sublist List.filter_sublist
    have sm : T ⊆ U := List.filter_sublist.subset
    have hm := pool_mapND g (hs ha) hn sm
    change T.length ≤ _
    rw [← List.length_map (fun u => a*u%L)]
    apply hm.length_le_of_subset
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    rw [Nat.mul_comm]
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  rw [swap U A p] at low
  have he := Nat.le_trans low up
  have hpos := List.length_pos_of_mem g.2.2.2.1
  have a0 : 0<A.length := by
    have h1 := Nat.lt_of_not_ge (fun e => h ⟨_,g.2.2.2.1,e⟩)
    omega
  have q := Nat.mul_lt_mul_of_pos_left (show A.length < 2*(A.length/2+1) by omega) a0
  rw [← Nat.mul_assoc, Nat.mul_comm A.length 2] at q
  exact False.elim ((Nat.not_le_of_gt q) (Nat.le_trans (Nat.mul_le_mul_right _ hle) he))

theorem boundChain (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (ha : A.Nodup) (hs : A ⊆ U) (hr : (∀ x ∈ R, x%L ∈ U))
    (hspan : (∀ H : List Nat, (0<L ∧ 0<e ∧ H.Nodup ∧ 1%L∈H ∧
      (∀ a ∈ H, a<L) ∧ (∀ a ∈ H, a^e%L=1%L) ∧ (∀ a ∈ H, ∀ b ∈ H, a*b%L∈H)) → H ⊆ U → (∀ x ∈ R, x%L ∈ H) → U ⊆ H)) (D c : Nat) (h : ∀ x ∈ R, D*((A.filter fun a => decide (x*a%L ∉ A))).length ≤ c)
    (k : Nat) :
    ∃ H : List Nat, (0<L ∧ 0<e ∧ H.Nodup ∧ 1%L∈H ∧
      (∀ a ∈ H, a<L) ∧ (∀ a ∈ H, a^e%L=1%L) ∧ (∀ a ∈ H, ∀ b ∈ H, a*b%L∈H)) ∧ H ⊆ U ∧ (2^k ≤ H.length ∨ U ⊆ H) ∧
      ∀ u ∈ H, D*((A.filter fun a => decide (u*a%L ∉ A))).length ≤ k*e*c := by
  induction k with
  | zero =>
    obtain ⟨f,hs'⟩ := trivialPool g
    refine ⟨_,f,hs',.inl (Nat.le_refl _),?_⟩
    intro u hu
    rw [List.mem_singleton.mp hu, escapeMod, escapeId g hs, Nat.mul_zero]
    exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨H,f,hi,hsz,hf⟩ := ih
    by_cases hx : ∃ x ∈ R, x%L ∉ H
    · obtain ⟨x,hx,hx'⟩ := hx
      have hxU := hr _ hx
      have hd : 2^k ≤ H.length := hsz.elim id (fun eq => False.elim (hx' (eq hxU)))
      obtain ⟨W,fw,hw,hl,hc⟩ := enlarge g f hi _ hxU hx'
      refine ⟨W,fw,hw,.inl ?_,?_⟩
      · rw [Nat.pow_succ,Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_left _ hd) hl
      intro a hw'
      obtain ⟨b,hb,i,hi',rfl⟩ := hc _ hw'
      have hpow : D*((A.filter fun a => decide (((x%L)^i)*a%L ∉ A))).length ≤ e*c := by
        have hf' := Nat.mul_le_mul_left D (escapePow g ha hs hxU i)
        rw [escapeMod,← Nat.mul_assoc, Nat.mul_comm D i, Nat.mul_assoc] at hf'
        exact Nat.le_trans hf' (Nat.mul_le_mul (Nat.le_of_lt hi') (h _ hx))
      rw [escapeMod,Nat.succ_mul, Nat.add_mul]
      have hstep := Nat.mul_le_mul_left D (escapeMul (x:=b) g ha hs (pool_powMem g _ hxU i))
      rw [← escapeMod L A (b*((x%L)^i%L)), Nat.mul_mod_mod, escapeMod,
        escapeMod L A ((x%L)^i), Nat.mul_add] at hstep
      exact Nat.le_trans hstep (Nat.add_le_add (hf _ hb) hpow)
    have covers : (∀ x ∈ R, x%L ∈ H) := by
      intro x hx'
      exact Classical.byContradiction (fun hn => hx ⟨x,hx',hn⟩)
    refine ⟨H,f,hi,.inr (hspan H f hi covers),?_⟩
    intro u hu
    rw [Nat.succ_mul,Nat.add_mul]
    exact Nat.le_trans (hf _ hu) (Nat.le_add_right _ _)

theorem expand (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (ha : A.Nodup) (hs : A ⊆ U) (hr : (∀ x ∈ R, x%L ∈ U))
    (hspan : (∀ H : List Nat, (0<L ∧ 0<e ∧ H.Nodup ∧ 1%L∈H ∧
      (∀ a ∈ H, a<L) ∧ (∀ a ∈ H, a^e%L=1%L) ∧ (∀ a ∈ H, ∀ b ∈ H, a*b%L∈H)) → H ⊆ U → (∀ x ∈ R, x%L ∈ H) → U ⊆ H)) (r : Nat) (hU : U.length ≤ 2^r)
    (hp : 0<A.length) (hle : 2*A.length ≤ U.length) :
    ∃ x ∈ R, A.length ≤ (2*(r+1)*e)*((A.filter fun a => decide (x*a%L ∉ A))).length := by
  apply Classical.byContradiction
  intro hn
  have small : ∀ x ∈ R, (2*(r+1)*e)*((A.filter fun a => decide (x*a%L ∉ A))).length ≤ A.length-1 := by
    intro x hx
    have := Nat.lt_of_not_ge (fun eh => hn ⟨x,hx,eh⟩)
    omega
  obtain ⟨H,f,hi,hsz,hf⟩ := boundChain g ha hs hr hspan _ _ small (r+1)
  have hfull : U ⊆ H := by
    rcases hsz with h|h
    · have hlt := Nat.pow_lt_pow_right (show 1<2 by decide) (Nat.lt_succ_self r)
      have := f.2.2.1.length_le_of_subset hi
      omega
    exact h
  obtain ⟨u,hu,he⟩ := largeEscape g hs hle
  have hu' := hf _ (hfull hu)
  have h1 := Nat.mul_le_mul_left ((r+1)*e) he
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, ← Nat.mul_assoc] at h1
  have ep := Nat.mul_pos (Nat.succ_pos r) g.2.1
  have := Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hu') ep
  omega

theorem start (hs : S.Nodup) (hc : (∀ x ∈ S, x%L ∈ U)) (hpos : 0<S.length) :
    ∃ A R : List Nat, (R ⊆ S ∧ R.Nodup ∧ A.Nodup ∧ A ⊆ U ∧
      ∀ a ∈ A, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ R) ∧ Z ≠ [] ∧ Z.prod%L=a) ∧ S.length ≤ R.length+1 ∧ 1≤A.length := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hpos
  refine ⟨[x%L],S.erase x,⟨List.erase_sublist.subset, hs.erase x, by simp,?_,?_⟩,?_,Nat.le_refl 1⟩
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact hc _ hx
  · intro a ha
    refine ⟨[x],by simp,?_,?_,by simp,?_⟩
    · intro y hy
      rwa [List.mem_singleton.mp hy]
    · intro y hy
      rw [List.mem_singleton.mp hy]
      exact hs.not_mem_erase
    · rw [List.mem_singleton.mp ha,List.prod_cons,List.prod_nil,Nat.mul_one]
  · rw [List.length_erase_of_mem hx]
    omega

theorem grow (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (h : (R ⊆ S ∧ R.Nodup ∧ A.Nodup ∧ A ⊆ U ∧
      ∀ a ∈ A, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ R) ∧ Z ≠ [] ∧ Z.prod%L=a))
    (hc : (∀ x ∈ S, x%L ∈ U)) {x : Nat} (hx : x∈R) :
    ∃ B T : List Nat, (T ⊆ S ∧ T.Nodup ∧ B.Nodup ∧ B ⊆ U ∧
      ∀ a ∈ B, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ T) ∧ Z ≠ [] ∧ Z.prod%L=a) ∧ R.length ≤ T.length+1 ∧
      B.length = A.length + ((A.filter fun a => decide (x*a%L ∉ A))).length := by
  let C := (A.filter fun a => decide ((x%L)*a%L ∉ A))
  let B := A ++ C.map fun a => x%L*a%L
  have hxU := hc _ (h.1 hx)
  have sub : C ⊆ A := List.filter_sublist.subset
  have nd : B.Nodup := by
    refine List.nodup_append.mpr ⟨h.2.2.1,
      pool_mapND g hxU (h.2.2.1.sublist List.filter_sublist) (List.Subset.trans sub h.2.2.2.1),?_⟩
    intro a ha b hb he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    exact (escapes.mp hu).2 (he ▸ ha)
  refine ⟨B,R.erase x,⟨List.Subset.trans List.erase_sublist.subset h.1,h.2.1.erase x,nd,?_,?_⟩,?_,?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · exact h.2.2.2.1 hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact g.2.2.2.2.2.2 _ hxU _ (h.2.2.2.1 (sub ha))
  · intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨T,hn,hs,hd,hk,he⟩ := h.2.2.2.2 _ hb
      exact ⟨T,hn,hs,fun _ hu hv => hd _ hu (List.mem_of_mem_erase hv),hk,he⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨T,hn,hs,hd,_,he⟩ := h.2.2.2.2 _ (sub ha)
    refine ⟨x::T,List.nodup_cons.mpr ⟨fun ht => hd _ ht hx,hn⟩,?_,?_,by simp,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|ht
      · exact h.1 hx
      exact hs ht
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|ht
      · exact h.2.1.not_mem_erase
      exact fun hv => hd _ ht (List.mem_of_mem_erase hv)
    · rw [List.prod_cons,← he,Nat.mod_mul_mod,Nat.mul_mod_mod]
  · rw [List.length_erase_of_mem hx]
    omega
  · unfold B C
    rw [List.length_append,List.length_map,escapeMod]

/-- Consume at most D terms to double the number of represented products,
unless it already exceeds half the group. -/
theorem doubleBlock (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (r M D : Nat) (hd : D=2*(r+1)*e)
    (hu : U.length ≤ 2^r) (hc : (∀ x ∈ S, x%L ∈ U))
    (hspan : ∀ T : List Nat, T ⊆ S → T.Nodup → M<T.length → (∀ H : List Nat, (0<L ∧ 0<e ∧ H.Nodup ∧ 1%L∈H ∧
      (∀ a ∈ H, a<L) ∧ (∀ a ∈ H, a^e%L=1%L) ∧ (∀ a ∈ H, ∀ b ∈ H, a*b%L∈H)) → H ⊆ U → (∀ x ∈ T, x%L ∈ H) → U ⊆ H))
    (startBundle : (R ⊆ S ∧ R.Nodup ∧ A.Nodup ∧ A ⊆ U ∧
      ∀ a ∈ A, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ R) ∧ Z ≠ [] ∧ Z.prod%L=a)) (hsize : M+D < R.length) (ha : 0<A.length) :
    ∃ B T : List Nat, (T ⊆ S ∧ T.Nodup ∧ B.Nodup ∧ B ⊆ U ∧
      ∀ a ∈ B, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ T) ∧ Z ≠ [] ∧ Z.prod%L=a) ∧ R.length ≤ T.length + D ∧
      (U.length < 2*B.length ∨ 2*A.length ≤ B.length) := by
  have dp : 0<D := by rw [hd]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) g.2.1
  have loop (m : Nat) (hm : m ≤ D) :
      ∃ B T : List Nat, (T ⊆ S ∧ T.Nodup ∧ B.Nodup ∧ B ⊆ U ∧
      ∀ a ∈ B, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ T) ∧ Z ≠ [] ∧ Z.prod%L=a) ∧ R.length ≤ T.length + m ∧
        (U.length < 2*B.length ∨ (D+m)*A.length ≤ D*B.length) := by
    induction m with
    | zero => exact ⟨A,R,startBundle,Nat.le_refl _, .inr (Nat.le_refl _)⟩
    | succ m ih =>
      obtain ⟨B,T,hb,hl,hb'⟩ := ih (by omega)
      by_cases half : U.length < 2*B.length
      · exact ⟨B,T,hb,by omega,.inl half⟩
      have bound := hb'.resolve_left half
      have hmin : A.length ≤ B.length := by
        have h := Nat.mul_le_mul_right A.length (Nat.le_add_right D m)
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h bound) dp
      have ht : (∀ x ∈ T, x%L ∈ U) := fun x hx => hc x (hb.1 hx)
      obtain ⟨x,hx,hnew⟩ := expand g hb.2.2.1 hb.2.2.2.1 ht
        (hspan T hb.1 hb.2.1 (by omega)) r hu (by omega) (by omega)
      rw [← hd] at hnew
      obtain ⟨C,V,hc',hv,hlen⟩ := grow g hb hc hx
      refine ⟨C,V,hc',by omega,.inr ?_⟩
      rw [show D+m.succ=(D+m).succ by omega,Nat.succ_mul,hlen,Nat.mul_add]
      exact Nat.add_le_add bound (Nat.le_trans hmin hnew)
  obtain ⟨B,T,hb,hl,hb'⟩ := loop D (Nat.le_refl _)
  refine ⟨B,T,hb,hl,?_⟩
  rcases hb' with h|h
  · exact .inl h
  rw [show D+D=D*2 by omega, Nat.mul_assoc] at h
  exact .inr (Nat.le_of_mul_le_mul_left h dp)

theorem bigBlock (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (r M D : Nat) (hd : D=2*(r+1)*e)
    (hu : U.length ≤ 2^r) (hc : (∀ x ∈ S, x%L ∈ U)) (hs : S.Nodup)
    (hspan : ∀ T : List Nat, T ⊆ S → T.Nodup → M<T.length → (∀ H : List Nat, (0<L ∧ 0<e ∧ H.Nodup ∧ 1%L∈H ∧
      (∀ a ∈ H, a<L) ∧ (∀ a ∈ H, a^e%L=1%L) ∧ (∀ a ∈ H, ∀ b ∈ H, a*b%L∈H)) → H ⊆ U → (∀ x ∈ T, x%L ∈ H) → U ⊆ H))
    (hsize : M+(r*D+1) < S.length) :
    ∃ A R : List Nat, (R ⊆ S ∧ R.Nodup ∧ A.Nodup ∧ A ⊆ U ∧
      ∀ a ∈ A, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ R) ∧ Z ≠ [] ∧ Z.prod%L=a) ∧ S.length ≤ R.length+(r*D+1) ∧ U.length < 2*A.length := by
  have loop (i : Nat) (hi : i ≤ r) :
      ∃ A R : List Nat, (R ⊆ S ∧ R.Nodup ∧ A.Nodup ∧ A ⊆ U ∧
      ∀ a ∈ A, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ R) ∧ Z ≠ [] ∧ Z.prod%L=a) ∧ S.length ≤ R.length+(i*D+1) ∧
        (U.length < 2*A.length ∨ 2^i ≤ A.length) := by
    induction i with
    | zero =>
      obtain ⟨A,R,ha,hr,hl⟩ := start hs hc (by omega)
      rw [Nat.zero_mul]
      exact ⟨A,R,ha,hr,.inr hl⟩
    | succ i ih =>
      obtain ⟨A,R,ha,hr,hl⟩ := ih (by omega)
      rw [Nat.succ_mul]
      rcases hl with hl|hl
      · exact ⟨A,R,ha,by omega,.inl hl⟩
      have h := Nat.mul_le_mul_right D hi
      rw [Nat.succ_mul] at h
      obtain ⟨B,T,hb,ht,hb'⟩ := doubleBlock g r M D hd hu hc hspan ha (by omega)
        (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hl)
      refine ⟨B,T,hb,by omega,?_⟩
      rcases hb' with hl'|hl'
      · exact .inl hl'
      rw [Nat.pow_succ,Nat.mul_comm (2^i) 2]
      exact .inr (Nat.le_trans (Nat.mul_le_mul_left _ hl) hl')
  obtain ⟨A,R,ha,hr,hl⟩ := loop r (Nat.le_refl _)
  have hp := List.length_pos_of_mem g.2.2.2.1
  exact ⟨A,R,ha,hr,by omega⟩

theorem intersectBlocks (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (hs : A ⊆ U) (ht : B ⊆ U) (ha : A.Nodup)
    (hb : B.Nodup) (h1 : U.length < 2*A.length) (h2 : U.length < 2*B.length) :
    ∃ a ∈ A, ∃ b ∈ B, a*b%L=1%L := by
  apply Classical.byContradiction
  intro hn
  let f := fun b : Nat => b^(e-1)%L
  have inv (b : Nat) (h : b∈B) : f b * b % L = 1%L := by
    unfold f
    rw [Nat.mod_mul_mod]
    exact invMul b g.2.1 (g.2.2.2.2.2.1 _ (ht h))
  have invMem (b : Nat) (h : b∈B) : f b ∈ U := pool_powMem g _ (ht h) _
  have nd : (B.map f).Nodup := by
    apply mapND hb
    intro a h b h' he
    apply pool_cancel g (ht h) (ht h') (invMem _ h)
    exact (inv a h).trans (by rw [he,inv _ h'])
  have ab : (A ++ B.map f).Nodup := by
    refine List.nodup_append.mpr ⟨ha,nd,?_⟩
    intro a ha' b hb' he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb'
    exact hn ⟨a,ha',z,hz,by rw [he,inv _ hz]⟩
  have h := ab.length_le_of_subset (l₂:=U) (by
    intro a h
    rcases List.mem_append.mp h with h|h
    · exact hs h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact invMem b hb)
  rw [List.length_append,List.length_map] at h
  omega

theorem combine {T : List Nat} (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (ha : (R ⊆ S ∧ R.Nodup ∧ A.Nodup ∧ A ⊆ U ∧
      ∀ a ∈ A, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ S ∧ (∀ u ∈ Z, u ∉ R) ∧ Z ≠ [] ∧ Z.prod%L=a))
    (hb : (T ⊆ R ∧ T.Nodup ∧ B.Nodup ∧ B ⊆ U ∧
      ∀ a ∈ B, ∃ Z : List Nat, Z.Nodup ∧ Z ⊆ R ∧ (∀ u ∈ Z, u ∉ T) ∧ Z ≠ [] ∧ Z.prod%L=a)) (h1 : U.length < 2*A.length) (h2 : U.length < 2*B.length) :
    (∃ T : List Nat, T.Nodup ∧ T ⊆ S ∧ T ≠ [] ∧ T.prod%L=1%L) := by
  obtain ⟨a,ha',b,hb',he⟩ := intersectBlocks g ha.2.2.2.1 hb.2.2.2.1 ha.2.2.1 hb.2.2.1 h1 h2
  obtain ⟨X,hx,hxs,hxr,hxn,hxp⟩ := ha.2.2.2.2 _ ha'
  obtain ⟨Y,hy,hyr,_,_,hyp⟩ := hb.2.2.2.2 _ hb'
  refine ⟨X++Y,List.nodup_append.mpr ⟨hx,hy,?_⟩,?_,?_,?_⟩
  · intro x h y h' hxy
    exact hxr _ h (hyr (hxy.symm ▸ h'))
  · intro x hw
    rcases List.mem_append.mp hw with h|h
    · exact hxs h
    exact ha.1 (hyr h)
  · intro h
    exact hxn (List.append_eq_nil_iff.mp h).1
  · rw [List.prod_append]
    rw [← hxp, ← hyp, Nat.mod_mul_mod,Nat.mul_mod_mod] at he
    exact he

theorem blockCost (e r : Nat) (he : 0<e) :
    12*e*(r+1)^3+2*((r+1)*(2*(r+1+1)*e)+1) ≤ 12*e*(r+1+1)^3 := by
  have id : 12*e*(r+1+1)^3 = 12*e*(r+1)^3 + 2*((r+1)*(2*(r+1+1)*e)) +
      32*e*r^2+96*e*r+76*e := by grind only
  rw [id]; omega

theorem weak (r : Nat) (g : (0<L ∧ 0<e ∧ U.Nodup ∧ 1%L∈U ∧
      (∀ a ∈ U, a<L) ∧ (∀ a ∈ U, a^e%L=1%L) ∧ (∀ a ∈ U, ∀ b ∈ U, a*b%L∈U))) (hu : U.length ≤ 2^r)
    (hs : S.Nodup) (hc : (∀ x ∈ S, x%L ∈ U)) (hsize : 12*e*(r+1)^3 < S.length) :
    (∃ T : List Nat, T.Nodup ∧ T ⊆ S ∧ T ≠ [] ∧ T.prod%L=1%L) := by
  induction r generalizing S U with
  | zero =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hsize)
    have he : x%L = 1%L := by
      by_cases hm : x%L = 1%L
      · exact hm
      have nd : [x%L,1%L].Nodup := by simp [hm]
      have sm : [x%L,1%L] ⊆ U := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact hc _ hx
        rw [List.mem_singleton.mp h]
        exact g.2.2.2.1
      have h := nd.length_le_of_subset sm
      change 2 ≤ _ at h
      change _ ≤ 1 at hu
      omega
    refine ⟨[x], by simp, ?_, by simp,?_⟩
    · intro y hy
      rwa [List.mem_singleton.mp hy]
    · rw [List.prod_cons,List.prod_nil,Nat.mul_one,he]
  | succ r ih =>
    apply Classical.byContradiction
    intro hw
    let M := 12*e*(r+1)^3
    let D := 2*(r+1+1)*e
    have hl : M+2*((r+1)*D+1) < S.length :=
      Nat.lt_of_le_of_lt (blockCost e r g.2.1) hsize
    have hspan : ∀ T : List Nat, T ⊆ S → T.Nodup → M<T.length → (∀ H : List Nat, (0<L ∧ 0<e ∧ H.Nodup ∧ 1%L∈H ∧
      (∀ a ∈ H, a<L) ∧ (∀ a ∈ H, a^e%L=1%L) ∧ (∀ a ∈ H, ∀ b ∈ H, a*b%L∈H)) → H ⊆ U → (∀ x ∈ T, x%L ∈ H) → U ⊆ H) := by
      intro T ht hn hm H f hi hc'
      intro x hx
      apply Classical.byContradiction
      intro hx'
      have h := pool_coset g f hi hx hx'
      rw [Nat.pow_succ] at hu
      obtain ⟨V,hv,hvt,hvn,he⟩ := ih f (by omega) hn hc' hm
      exact hw ⟨V,hv,List.Subset.trans hvt ht,hvn,he⟩
    obtain ⟨A,R,ha,hr,h1⟩ := bigBlock g (r+1) M D rfl hu hc hs hspan (by omega)
    obtain ⟨B,T,hb,_,h2⟩ := bigBlock g (r+1) M D rfl hu
      (S:=R) (fun x hx => hc _ (ha.1 hx)) ha.2.1
      (fun T ht => hspan T (List.Subset.trans ht ha.1)) (by omega)
    exact hw (combine g ha hb h1 h2)

theorem all (L e r : Nat) (hl : 0<L) (he : 0<e) (hu : L≤2^r)
    (S : List Nat) (hs : S.Nodup) (hc : ∀ x∈S,x^e%L=1%L)
    (hsize : 12*e*(r+1)^3 < S.length) : (∃ T : List Nat, T.Nodup ∧ T ⊆ S ∧ T ≠ [] ∧ T.prod%L=1%L) := by
  obtain ⟨U,g,hg,hS⟩ := ambient L e hl he
  exact weak r g (Nat.le_trans hg hu) hs (fun x hx => hS x (hc x hx)) hsize

end ProductOne

theorem weakDavenport :
  ∀ L e r : ℕ, 0 < L → 0 < e → L ≤ 2^r →
    (∀ x : ℕ, x.Coprime L → x^e ≡ 1 [MOD L]) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Coprime L) → 12*e*(r+1)^3 < S.card →
      ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I,p) ≡ 1 [MOD L] := by
  intro L e r hl he hu hpow S hc hs
  obtain ⟨T,hn,ht,hne,h⟩ := ProductOne.all L e r hl he hu S.toList (Finset.nodup_toList S)
    (fun x hx => hpow x (hc x (Finset.mem_toList.mp hx)))
    (by rw [Finset.length_toList]; exact hs)
  refine ⟨T.toFinset,?_,(List.toFinset_nonempty_iff T).mpr hne,?_⟩
  · intro x hx
    exact Finset.mem_toList.mp (ht (List.mem_toFinset.mp hx))
  · rw [List.prod_toFinset (fun p : ℕ => p) hn]
    change (T.map id).prod % L = 1%L
    rw [List.map_id]
    exact h

open Finset Filter

namespace AGPWindow


theorem growth (j : Nat) (hj : 12 ≤ j) :
    1000*(2^j)*(4000*j) ≤ 2^(4*(j-1)) := by
  obtain ⟨d, rfl⟩ : ∃ d : Nat, j=12+d := ⟨j-12,by omega⟩
  clear hj
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 12+d.succ=12+d+1 by omega, Nat.pow_succ 2 (12+d),
      show 4*(12+d+1-1)=4*(12+d-1)+4 by omega, Nat.pow_add 2 (4*(12+d-1)) 4]
    have e : 2*(4000*(12+d+1)) ≤ 4000*(12+d)*2^4 := by omega
    calc
      _ = 1000*2^(12+d) * (2*(4000*(12+d+1))) := by grind only
      _ ≤ 1000*2^(12+d) * (4000*(12+d)*2^4) := Nat.mul_le_mul_left _ e
      _ = 1000*2^(12+d)*(4000*(12+d))*2^4 := by rw [← Nat.mul_assoc _ _ (2^4)]
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem window (J N : Nat) (hN : 2^(2^(4*(J+12))) ≤ N) :
    ∃ j t : Nat, J ≤ j ∧ 1 < (2^(4000*j)) ∧ 1000*(2^j) ≤ t ∧
      (2^j)+2 ≤ t ∧ (2*t)^1000 ≤ (2^(4000*j)) ∧
      (2^(4000*j))^t ≤ N ∧ N < (2^(4000*j))^(t+1) := by
  have hn : N ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hN)
  have hL := (Nat.le_log2 hn).mpr hN
  have hL' : N.log2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hL)
  have hk := (Nat.le_log2 hL').mpr hL
  let j := N.log2.log2/4+1
  let t := N.log2/(4000*j)
  have jl : J+12 ≤ j := by unfold j; omega
  have lo : 2^(4*(j-1)) ≤ N.log2 := (Nat.le_log2 hL').mp (by unfold j; omega)
  have hi : N.log2 < 2^(4*j) := (Nat.log2_lt hL').mp (by unfold j; omega)
  have ht : 1000*(2^j) ≤ t :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4000*j)).mpr (Nat.le_trans (growth j (by omega)) lo)
  have hl : 4000*j*t ≤ N.log2 := Nat.mul_div_le _ _
  have hlt : N.log2 < 4000*j*(t+1) := by
    rw [Nat.mul_succ]
    have h := Nat.div_add_mod N.log2 (4000*j)
    have h' := Nat.mod_lt N.log2 (by omega : 0 < 4000*j)
    unfold t
    omega
  have h2t : 2*t ≤ 2^(4*j) := by
    have := Nat.mul_le_mul_right t (show 2 ≤ 4000*j by omega)
    omega
  have hp : 0 < (2^j) := Nat.pow_pos (by decide)
  refine ⟨j,t,by omega,?_,ht,by omega,?_,?_,?_⟩
  · exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 0 < 4000*j)
  · rw [show 4000*j=4*j*1000 by omega, Nat.pow_mul]
    exact Nat.pow_le_pow_left h2t 1000
  · rw [← Nat.pow_mul]
    exact (Nat.le_log2 hn).mp hl
  · rw [← Nat.pow_mul]
    exact (Nat.log2_lt hn).mp hlt

theorem swapPow (a m n : Nat) : (a^m)^n = (a^n)^m := by
  rw [← Nat.pow_mul, Nat.mul_comm m n, Nat.pow_mul]

theorem cardBound (b m t : Nat) (hb : 1 < b) (hmt : b^289 ≤ m^1000)
    (ht : (2*t)^1000 ≤ b) : 2*t ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 1000≠0)).mp
  have h : b^1 ≤ b^289 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at h
  exact Nat.le_trans ht (Nat.le_trans h hmt)

theorem binomialMass (b m t A : Nat) (hb : 1 < b) (hm : b^289 ≤ m^1000)
    (ht : (2*t)^1000 ≤ b) (ha : m^t ≤ A*(2*t)^t) : b^(288*t) ≤ A^1000 := by
  have g := Nat.pow_le_pow_left hm t
  rw [swapPow m 1000 t] at g
  have u := Nat.pow_le_pow_left ha 1000
  rw [Nat.mul_pow, swapPow (2*t) t 1000] at u
  have v := Nat.mul_le_mul_left (A^1000) (Nat.pow_le_pow_left ht t)
  have r := Nat.le_trans g (Nat.le_trans u v)
  rw [← Nat.pow_mul, show 289*t=288*t+t by omega, Nat.pow_add] at r
  exact Nat.le_of_mul_le_mul_right r (Nat.pow_pos (by omega))

theorem ratio (N b m n t A B : Nat) (hb : 1 < b) (hm : b^289 ≤ m^1000)
    (ht : (2*t)^1000 ≤ b) (hn : 1000*n ≤ t) (hnp : 0 < n)
    (hup : N < b^(t+1)) (ha : m^t ≤ A*(2*t)^t) (hb' : B ≤ b^n) :
    (N+1)^2 * B^7 < A^7 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 1000 ≠ 0)).mp
  have h0 := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_of_lt hup) 2)
    (Nat.pow_le_pow_left hb' 7)
  have h1 := Nat.pow_le_pow_left h0 1000
  rw [← Nat.pow_mul b, ← Nat.pow_mul b, ← Nat.pow_add, ← Nat.pow_mul b] at h1
  have h2 := Nat.pow_le_pow_left (binomialMass b m t A hb hm ht ha) 7
  rw [← Nat.pow_mul b, swapPow A 1000 7] at h2
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right hb (by omega)) h2)


theorem compare (j m : Nat) (h : 2^(1156*j) ≤ m) : (2^(4000*j))^289 ≤ m^1000 := by
  have a := Nat.pow_le_pow_left h 1000
  rw [← Nat.pow_mul] at a ⊢
  rw [show 4000*j*289=1156*j*1000 by omega]
  exact a

theorem groupBound (j e : Nat) (hj : 16 ≤ j) (he : e ≤ 2^(j/8)) :
    12*e*(2^(j/8)+1)^3 ≤ 2^j := by
  have hp : 0 < (2 : Nat)^(j/8) := Nat.pow_pos (by decide)
  calc
    _ ≤ 12*2^(j/8)*(2*2^(j/8))^3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ he)
      (Nat.pow_le_pow_left (by omega) 3)
    _ = 96*(2^(j/8))^4 := by grind only
    _ ≤ 2^7 * (2^(j/8))^4 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)


/-- Avoid any asymptotic estimates on factorials. -/
theorem chooseLower (m t : ℕ) (ht : 2*t ≤ m) : m^t ≤ m.choose t*(2*t)^t := by
  calc
    m^t ≤ (2*(m+1-t))^t := Nat.pow_le_pow_left (by omega) t
    _ = 2^t*(m+1-t)^t := Nat.mul_pow _ _ _
    _ ≤ 2^t*m.descFactorial t := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m t)
    _ = 2^t*(t.factorial*m.choose t) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^t*(t^t*m.choose t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow t))
    _ = m.choose t*(2*t)^t := by rw [Nat.mul_pow]; ac_rfl

theorem liftReal (X : ℝ) (N A B : ℕ) (hx : 0 ≤ X) (hN : X < (N : ℝ)+1)
    (h : (N+1)^2 * B^7 < A^7) : X^(2/7 : ℝ) * (B : ℝ) < (A : ℝ) := by
  have h' : ((N : ℝ)+1)^2*(B : ℝ)^7 < (A : ℝ)^7 := by exact_mod_cast h
  have eq : (X^(2/7 : ℝ))^7 = X^2 := by
    rw [← Real.rpow_mul_natCast hx, show (2/7 : ℝ)*↑(7 : ℕ) = ↑(2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have e : (X^(2/7 : ℝ)*(B : ℝ))^7 < (A : ℝ)^7 := by
    rw [mul_pow, eq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hN.le 2)
      (by positivity)) h'
  by_contra! hle
  exact e.not_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 7)

theorem intervalCard (S : Finset ℕ) (b : ℕ) (hs : ∀ p ∈ S, 0 < p ∧ p ≤ b) :
    S.card ≤ b := by
  have h : S ⊆ Finset.Icc 1 b := fun p hp => Finset.mem_Icc.mpr (hs p hp)
  simpa using Finset.card_le_card h

/-- Remove all possible prime factors of L, retaining only distinct units. -/
theorem reservoir (L k j : ℕ) (hL : 0 < L) (hk : 0 < k)
    (hq : ∀ q ∈ L.primeFactors, q ≤ 2^(1000*j)) (E : Finset ℕ)
    (he : 2^(1156*j)+2^(1000*j) ≤ E.card)
    (hd : ∀ d ∈ E, d ∣ L ∧ (d*k+1).Prime ∧ d*k+1 ≤ 2^(4000*j)) :
    ∃ P : Finset ℕ, 2^(1156*j) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p ≤ 2^(4000*j) ∧ p.Coprime L ∧ ∃ d : ℕ, d ∣ L ∧ p=d*k+1 := by
  let Q := E.image (fun d => d*k+1)
  have hqcard : Q.card = E.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact Nat.mul_right_cancel hk (Nat.add_right_cancel hab)
  have hc := intervalCard L.primeFactors (2^(1000*j))
    (fun q h => ⟨Nat.pos_of_mem_primeFactors h,hq q h⟩)
  refine ⟨Q \ L.primeFactors, ?_, ?_⟩
  · exact Nat.le_trans (show 2^(1156*j) ≤ Q.card - L.primeFactors.card by omega)
      (Finset.le_card_sdiff _ _)
  intro p hp
  obtain ⟨h,m⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hdL,hp',hpb⟩ := hd d hd'
  exact ⟨hp',hpb,hp'.coprime_iff_not_dvd.mpr (fun hdiv =>
    m (Nat.mem_primeFactors.mpr ⟨hp',hdiv,hL.ne'⟩)),d,hdL,rfl⟩

theorem prodOne (I : Finset ℕ) (k : ℕ)
    (h : ∀ p ∈ I, p ≡ 1 [MOD k]) : (∏ p ∈ I,p) ≡ 1 [MOD k] := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.ModEq.refl]
  | insert a I ha ih =>
    rw [Finset.prod_insert ha]
    have hm := (h a (Finset.mem_insert_self _ _)).mul
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
    simpa only [Nat.mul_one] using hm

end AGPWindow

open AGPWindow

/-- Smooth moduli with small unit exponent and many small divisors. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∃ (L e : ℕ) (D : Finset ℕ),
    0 < L ∧ Squarefree L ∧ L ≤ 2^(2^(j/8)) ∧
    0 < e ∧ e ≤ 2^(j/8) ∧ (∀ x : ℕ, x.Coprime L → x^e ≡ 1 [MOD L]) ∧
    (∀ q ∈ L.primeFactors, q ≤ 2^(1000*j)) ∧
    (∑ q ∈ L.primeFactors, (1 : ℚ)/q) ≤ 1/100 ∧
    (∀ d ∈ D, d ∣ L ∧ d ≤ 2^(1664*j)) ∧ 2^(1157*j) ≤ D.card

/-- Prachar's step with explicit slack for factors of the modulus. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ (L : ℕ) (D : Finset ℕ), 0 < L → Squarefree L →
    (∀ q ∈ L.primeFactors, q ≤ 2^(1000*j)) →
    (∑ q ∈ L.primeFactors, (1 : ℚ)/q) ≤ 1/100 →
    (∀ d ∈ D, d ∣ L ∧ d ≤ 2^(1664*j)) → 2^(1157*j) ≤ D.card →
    ∃ (k : ℕ) (E : Finset ℕ), 0 < k ∧ k.Coprime L ∧
      2^(1156*j)+2^(1000*j) ≤ E.card ∧
      ∀ d ∈ E, d ∣ L ∧ (d*k+1).Prime ∧ d*k+1 ≤ 2^(4000*j)

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1.H1 := by
  rintro ⟨J,hJ⟩ ⟨K,hK⟩
  let R := J+K+16
  refine (eventually_ge_atTop (↑(2^(2^(4*(R+12))) : ℕ) : ℝ)).mono ?_
  intro X hX
  have hx : 0 ≤ X := le_trans (Nat.cast_nonneg _) hX
  obtain ⟨j,t,hj,hb,hnt,hgap,ht,hlo,hhi⟩ := AGPWindow.window R ⌊X⌋₊ (Nat.le_floor hX)
  have hj' : 16 ≤ j := by unfold R at hj; omega
  obtain ⟨L,e,D,hL,hs,hbL,he,he',hexp,hq,hrec,hD,hc⟩ := hJ j (by unfold R at hj; omega)
  obtain ⟨k,E,hk,hcop,hE,hD'⟩ := hK j (by unfold R at hj; omega) L D hL hs hq hrec hD hc
  obtain ⟨P,hp,hP⟩ := reservoir L k j hL hk hq E hE hD'
  have hm := AGPWindow.compare j P.card hp
  have hcard := intervalCard P (2^(4000*j))
    (fun p h => ⟨(hP p h).1.pos,(hP p h).2.1⟩)
  have ha := cardBound _ _ _ hb hm ht
  refine ⟨k*L,2^(4000*j),2^j,t,P,by omega,hgap,by omega,
    (Nat.cast_le.mpr hlo).trans (Nat.floor_le hx),?_,?_,?_⟩
  · intro p hp'
    obtain ⟨hprime,hpb,_,d,hd,e'⟩ := hP p hp'
    refine ⟨hprime,hpb,?_⟩
    rw [e',Nat.add_sub_cancel,Nat.mul_comm d k]
    exact Nat.mul_dvd_mul_left _ hd
  · intro S hS hsc
    obtain ⟨I,hI,hi,hl⟩ := weakDavenport L e (2^(j/8)) hL he hbL hexp S
      (fun p h => (hP p (hS h)).2.2.1) (Nat.lt_of_le_of_lt (groupBound j e hj' he') hsc)
    have hprod : (∏ p ∈ I,p) ≡ 1 [MOD k] := by
      apply prodOne
      intro p h
      obtain ⟨d,_,hd⟩ := (hP p (hS (hI h))).2.2.2
      subst p
      exact Nat.mul_modulus_add_modEq_iff.mpr (Nat.ModEq.refl 1)
    exact ⟨I,hI,hi,(Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hprod,hl⟩⟩
  · exact liftReal X ⌊X⌋₊ _ _ hx (Nat.lt_floor_add_one X)
      (AGPWindow.ratio _ _ _ _ _ _ _ hb hm ht hnt (Nat.pow_pos (by decide)) hhi
        (chooseLower P.card t ha)
        (Nat.le_trans (Nat.choose_le_pow _ _) (Nat.pow_le_pow_left hcard _)))

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R2
