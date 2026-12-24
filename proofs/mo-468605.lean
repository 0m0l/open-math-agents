import OMAStatements.S_mo_468605
import Mathlib

-- Problem: mo-468605
-- Upstream: https://mathoverflow.net/questions/468605
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_468605
namespace OMA.Aux_mo_468605

section
variable {A : ℕ → ℕ → Type} [∀ p q, AddCommGroup (A p q)]
    {dh : ∀ p q, A (p + 1) q →+ A p q}
    {dv : ∀ p q, A p (q + 1) →+ A p q}
    {c : ℕ}

lemma total
    (hh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (comm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (ac : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q)
    (n : ℕ) (hn : n < c) : IsAcyclicAt (Tot A) (dTot A dh dv) n := by
  intro x hx
  have step : ∀ k, k ≤ n + 1 → ∃ y : Tot A (n + 1),
      ∀ p q (h : p + q = n), q < k →
      dh p q (y ⟨(p+1,q), by omega⟩) +
        altSign p (dv p q (y ⟨(p,q+1), by omega⟩)) = x ⟨(p,q), h⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, by intros; omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, hy⟩ := ih (by omega)
      let p := n - k
      have hp : p + k = n := by unfold p; omega
      have solve : ∀ a b (h : a + b = n), b = k →
          ∃ z : A a (b+1), dh a b (y ⟨(a+1,b), by omega⟩) +
            altSign a (dv a b z) = x ⟨(a,b), h⟩ := by
        intro a b h hb
        have cyc : IsCycleAt (A a) (dv a) b
            (x ⟨(a,b), h⟩ - dh a b (y ⟨(a+1,b), by omega⟩)) := by
          cases b with
          | zero => trivial
          | succ b =>
            change dv a b _ = 0
            have eq : dh a b (x ⟨(a+1,b), by omega⟩) +
                altSign a (dv a b (x ⟨(a,b+1), h⟩)) = 0 := by
              cases n with
              | zero => omega
              | succ m =>
                change dTot A dh dv m x = 0 at hx
                exact congrFun hx ⟨(a,b), by omega⟩
            rw [← hy (a+1) b (by omega) (by omega), map_add, hh, zero_add] at eq
            rw [map_sub, ← comm, sub_eq_zero]
            unfold altSign at eq
            by_cases ha : a % 2 = 0
            · have ha' : (a+1) % 2 ≠ 0 := by omega
              simp only [ha, ha', if_true, if_false, map_neg, neg_add_eq_zero] at eq
              exact eq.symm
            · have ha' : (a+1) % 2 = 0 := by omega
              simp only [ha, ha', if_true, if_false, add_neg_eq_zero] at eq
              exact eq.symm
        obtain ⟨z,hz⟩ := ac a b (by omega) _ cyc
        refine ⟨altSign a z, ?_⟩
        unfold altSign
        split <;> simp only [map_neg, neg_neg, hz] <;> abel
      obtain ⟨z,hz⟩ := solve p k hp rfl
      let i : {t : ℕ × ℕ // t.1 + t.2 = n+1} := ⟨(p,k+1), by omega⟩
      refine ⟨Function.update y i z, ?_⟩
      intro a b h hb
      have ne : (⟨(a+1,b), by omega⟩ : {t : ℕ × ℕ // t.1 + t.2 = n+1}) ≠ i := by
        intro e
        have : b = k+1 := congrArg (fun t => t.val.2) e
        omega
      rw [Function.update_of_ne ne]
      by_cases e : b = k
      · subst b
        have : a = p := by omega
        subst a
        rw [Function.update_self]
        exact hz
      · have ne' : (⟨(a,b+1), by omega⟩ : {t : ℕ × ℕ // t.1 + t.2 = n+1}) ≠ i := by
          intro he
          have : b+1 = k+1 := congrArg (fun t => t.val.2) he
          omega
        rw [Function.update_of_ne ne']
        exact hy a b h (by omega)
  obtain ⟨y,hy⟩ := step (n+1) le_rfl
  refine ⟨y, ?_⟩
  funext t
  exact hy t.val.1 t.val.2 t.property (by omega)

lemma target {B : ℕ → Type} [∀ q, AddCommGroup (B q)]
    (hh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    {dB : ∀ q, B (q + 1) →+ B q} {ε : ∀ q, A 0 q →+ B q}
    (vv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (comm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (aug : ∀ q (x : A 0 (q + 1)), ε q (dv 0 q x) = dB q (ε (q + 1) x))
    (row : IsAugmentedRowExact A dh B ε)
    (ac : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q)
    (n : ℕ) (hn : n < c) : IsAcyclicAt B dB n := by
  obtain ⟨sur, kill, ker, ex⟩ := row
  have lift : ∀ q, q < c → ∀ p (x : A p q),
      IsRelCycleAt (A p) (dv p) (fun i => (dh p i).range) q x →
      ∃ y z, dv p q y = x - dh p q z := by
    intro q
    induction q with
    | zero =>
      intro h p x _
      obtain ⟨y,hy⟩ := ac p 0 h x trivial
      exact ⟨y,0,by simp [hy]⟩
    | succ q ih =>
      intro h p x hx
      obtain ⟨a,ha⟩ : ∃ a, dh p q a = dv p q x := hx
      have rel : IsRelCycleAt (A (p+1)) (dv (p+1))
          (fun i => (dh (p+1) i).range) q a := by
        cases q with
        | zero => trivial
        | succ q =>
          apply ex p q
          rw [comm, ha, vv]
      obtain ⟨z,w,hw⟩ := ih (by omega) (p+1) a rel
      obtain ⟨y,hy⟩ := ac p (q+1) h (x - dh p (q+1) z) (by
        change dv p q _ = 0
        rw [map_sub, ← comm, hw, map_sub, hh, sub_zero, ha, sub_self])
      exact ⟨y,z,hy⟩
  intro b hb
  obtain ⟨x,hx⟩ := sur n b
  have rel : IsRelCycleAt (A 0) (dv 0) (fun i => (dh 0 i).range) n x := by
    cases n with
    | zero => trivial
    | succ n =>
      apply ker n
      rw [aug,hx]
      exact hb
  obtain ⟨y,z,hy⟩ := lift n hn 0 x rel
  exact ⟨ε (n+1) y, by rw [← aug,hy,map_sub,kill,sub_zero,hx]⟩

end

section
variable {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C (n + 1) →+ C n}
    {C' : ℕ → Type} [∀ n, AddCommGroup (C' n)] {d' : ∀ n, C' (n + 1) →+ C' n}
    {f : ∀ n, C n →+ C' n}
    {L K : ∀ n, AddSubgroup (C n)} {L' K' : ∀ n, AddSubgroup (C' n)}

lemma boundary (dc : IsChainComplex C d) (n : ℕ) (x : C n)
    (hx : IsRelCycleAt C d K n x) (y : C (n+1)) :
    IsRelCycleAt C d K n (x - d n y) := by
  cases n with
  | zero => trivial
  | succ n =>
    change d n _ ∈ K n
    rw [map_sub, dc, sub_zero]
    exact hx

lemma extendIso (dc : IsChainComplex C d) (dc' : IsChainComplex C' d')
    (fm : IsChainMap C d C' d' f)
    (leK : ∀ n, K n ≤ L n) (leK' : ∀ n, K' n ≤ L' n)
    (fl : ∀ n (x : C n), x ∈ L n → f n x ∈ L' n)
    (fk : ∀ n (x : C n), x ∈ K n → f n x ∈ K' n)
    (prev : ∀ n, IsSubquotHIsoAt C d (fun _ => ⊤) L C' d' (fun _ => ⊤) L' f n)
    (n : ℕ)
    (gr : ∀ i, i ≤ n → IsSubquotHIsoAt C d L K C' d' L' K' f i) :
    IsSubquotHIsoAt C d (fun _ => ⊤) K C' d' (fun _ => ⊤) K' f n := by
  constructor
  · rintro x _ hx ⟨v,_,hv⟩
    have rel : IsRelCycleAt C d L n x := by
      cases n with
      | zero => trivial
      | succ n => exact leK n hx
    obtain ⟨y,_,hy⟩ := (prev n).1 x trivial rel ⟨v,trivial,leK' n hv⟩
    have rv : IsRelCycleAt C' d' L' (n+1) (v - f (n+1) y) := by
      change d' n _ ∈ L' n
      rw [map_sub, ← fm]
      have h := (L' n).sub_mem (fl n _ hy) (leK' n hv)
      rw [map_sub] at h
      convert h using 1
      abel
    obtain ⟨t,_,ht,u,_,hu⟩ := (prev (n+1)).2 _ trivial rv
    have hmem : x - d n (y+t) ∈ L n := by
      rw [map_add, ← sub_sub]
      exact (L n).sub_mem hy ht
    obtain ⟨z,_,hz⟩ := (gr n le_rfl).1 _ hmem (boundary dc n x hx (y+t))
      ⟨_,hu,by
        rw [map_sub, fm, map_add, map_add, map_sub, map_sub, map_sub, dc']
        convert hv using 1
        abel⟩
    exact ⟨y+t+z,trivial,by rw [map_add, ← sub_sub]; exact hz⟩
  · intro v _ hv
    have rel : IsRelCycleAt C' d' L' n v := by
      cases n with
      | zero => trivial
      | succ n => exact leK' n hv
    obtain ⟨x,_,hx,y,_,hy⟩ := (prev n).2 v trivial rel
    have adjust : ∃ t : C n, t ∈ L n ∧ IsRelCycleAt C d K n (x-t) := by
      cases n with
      | zero => exact ⟨0,(L 0).zero_mem,trivial⟩
      | succ n =>
        have rdx : IsRelCycleAt C d K n (d n x) := by
          cases n with
          | zero => trivial
          | succ n =>
            change d n _ ∈ K n
            rw [dc]
            exact (K n).zero_mem
        obtain ⟨t,ht,et⟩ := (gr n (by omega)).1 _ hx rdx
          ⟨_, (L' (n+1)).neg_mem hy, by
            rw [fm, map_neg, map_sub, map_sub, dc']
            change d' n v ∈ K' n at hv
            convert hv using 1
            abel⟩
        refine ⟨t,ht,?_⟩
        change d n _ ∈ K n
        rw [map_sub]
        exact et
    obtain ⟨t,ht,rt⟩ := adjust
    have mem : v - f n (x-t) - d' n y ∈ L' n := by
      rw [map_sub]
      convert (L' n).add_mem hy (fl n t ht) using 1
      abel
    have rv : IsRelCycleAt C' d' K' n (v - f n (x-t) - d' n y) := by
      apply boundary dc'
      cases n with
      | zero => trivial
      | succ n =>
        change d' n _ ∈ K' n
        rw [map_sub, ← fm]
        exact (K' n).sub_mem hv (fk n _ rt)
    obtain ⟨z,_,rz,w,_,hw⟩ := (gr n le_rfl).2 _ mem rv
    refine ⟨x-t+z,trivial,?_,y+w,trivial,?_⟩
    · cases n with
      | zero => trivial
      | succ n =>
        change d n _ ∈ K n
        rw [map_add]
        exact (K n).add_mem rt rz
    · rw [map_add,map_add]
      convert hw using 1
      abel

lemma botCycle (n : ℕ) (x : C n) :
    IsRelCycleAt C d (fun _ => ⊥) n x ↔ IsCycleAt C d n x := by
  cases n <;> rfl

lemma cycleDiff (dc : IsChainComplex C d) (n : ℕ) (x : C (n+1)) :
    IsCycleAt C d n (d n x) := by
  cases n with
  | zero => trivial
  | succ n => exact dc n x

lemma vanish (n : ℕ) (a : IsSubAcyclicAt C d L n) (b : IsSubAcyclicAt C' d' L' n) :
    IsSubquotHIsoAt C d L (fun _ => ⊥) C' d' L' (fun _ => ⊥) f n := by
  constructor
  · intro x hx cx _
    obtain ⟨y,hy,ey⟩ := a x hx ((botCycle n x).mp cx)
    exact ⟨y,hy,by simp [ey]⟩
  · intro x hx cx
    obtain ⟨y,hy,ey⟩ := b x hx ((botCycle n x).mp cx)
    refine ⟨0,(L n).zero_mem,?_,y,hy,by simp [ey]⟩
    cases n with
    | zero => trivial
    | succ n => exact map_zero (d n)

end
end OMA.Aux_mo_468605

open OMA.Aux_mo_468605

theorem OMA.solution : type_of% @OMA.S_mo_468605.main := by
  refine ⟨?_,?_,?_⟩
  · intro A inst dh dv B instB dB ε c hh vv comm aug row ac
    exact ⟨total hh comm ac, target hh vv comm aug row ac⟩
  · intro C inst d D instD e f G H dc de fm g1 h1 gl hl _ _ fg gr
    have quot : ∀ r, 1 ≤ r → ∀ n,
        IsSubquotHIsoAt C d (fun _ => ⊤) (G r) D e (fun _ => ⊤) (H r) f n := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        rw [show G 1 = fun _ => ⊤ from funext g1, show H 1 = fun _ => ⊤ from funext h1]
        intro n
        constructor
        · intro _ _ _ _
          exact ⟨0,trivial,trivial⟩
        · intro _ _ _
          refine ⟨0,trivial,?_,0,trivial,trivial⟩
          cases n <;> trivial
      | succ r hr ih =>
        intro n
        exact extendIso dc de fm (gl r) (hl r) (fg r) (fg (r+1)) ih n
          (fun i _ => gr r hr i)
    refine ⟨quot,?_⟩
    intro ac ae q
    let r := 2^q + 1
    refine extendIso dc de fm (fun _ => bot_le) (fun _ => bot_le) (fg r)
      (by intros; simp_all only [AddSubgroup.mem_bot, map_zero]) (quot r (Nat.succ_pos _)) q ?_
    intro i hi
    have lt : 2^i < r := Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) hi)
    exact vanish i (ac r i lt) (ae r i lt)
  · intro C inst d G dc _ ac q r hr
    constructor
    · rintro x _ hx ⟨y,_,hy⟩
      change x - d q y ∈ G r q at hy
      obtain ⟨z,_,hz⟩ := ac r q hr _ hy ((botCycle q _).mp (boundary dc q x hx y))
      refine ⟨y+z,trivial,?_⟩
      rw [map_add, hz, add_comm, sub_add_cancel, sub_self]
      exact AddSubgroup.zero_mem _
    · intro x _ hx
      cases q with
      | zero => exact ⟨x,trivial,trivial,0,trivial,by simp⟩
      | succ q =>
        have lt : 2^q < r := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ q)) hr
        obtain ⟨y,hy,ey⟩ := ac r q lt _ hx (cycleDiff dc q x)
        refine ⟨x-y,trivial,?_,0,trivial,?_⟩
        · change d q (x-y) = 0
          rw [map_sub,ey,sub_self]
        · simpa using hy
