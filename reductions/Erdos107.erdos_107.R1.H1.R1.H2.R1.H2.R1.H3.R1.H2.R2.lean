import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R2
-- Credit: @Smart-turtle

/-!
Eliminate label 15 by reachability on pairs of the first fifteen labels.
A vertex (a,b) stands for a positive final turn a,b,15. A negative four-edge
chain forces its last pair positive, while a positive three-edge chain forbids
its last pair. Packet consistency gives two directed arcs per triple. A
negative chain and a positive chain with the same first label give two
further kinds of arcs, from the exclusion of joined chains.

Each remaining claim asks for a path from a forced pair to a forbidden pair
in that 105-vertex graph. Equivalently, every forward-closed set of pairs
containing the sources hits the forbidden set. The two flank signs partition
the fifteen-label search. No terminal-pair flags or sixteenth label remain.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2

def H1 : Prop :=
  ∀ g : Fin 15 → Fin 15 → Fin 15 → Bool,
    (∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) →
    g 6 7 8 = true → g 6 7 9 = true → g 7 8 9 = false → g 6 8 9 = true →
    (∀ a b c d e, a < b → b < c → c < d → d < e →
      g a b c = true → g b c d = true → g c d e ≠ true) →
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
      g a b c = false → g b c d = false → g c d e = false → g d e f ≠ false) →
    (∀ a b c d e f, a < b → b < c → c < f → a < d → d < e → e < f →
      g a b c = true → g b c f = true → g a d e = false → g d e f ≠ false) →
    (∀ a b c d e f, a < b → b < f → a < c → c < d → d < e → e < f →
      g a b f = true → g a c d = false → g c d e = false → g d e f ≠ false) →
    g 3 4 5 = false → g 10 11 12 = false →
    let arc : Fin 15 × Fin 15 → Fin 15 × Fin 15 → Prop := fun x y =>
      (∃ a b c, a < b ∧ b < c ∧ g a b c = true ∧
        ((x = (b,c) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (a,b)))) ∨
      (∃ a b c, a < b ∧ b < c ∧ g a b c = false ∧
        ((x = (a,b) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (b,c)))) ∨
      (∃ a b c d e, a < b ∧ b < c ∧ a < d ∧ d < e ∧
        g a b c = true ∧ g a d e = false ∧ x = (b,c) ∧ y = (d,e)) ∨
      (∃ a b c d e, a < b ∧ a < c ∧ c < d ∧ d < e ∧
        g a c d = false ∧ g c d e = false ∧ x = (a,b) ∧ y = (d,e))
    ∃ a b c d e j k l m, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      g a b c = false ∧ g b c d = false ∧ g c d e = false ∧
      j < k ∧ k < l ∧ l < m ∧ g j k l = true ∧ g k l m = true ∧
      Relation.ReflTransGen arc (d,e) (l,m)

def H2 : Prop :=
  ∀ g : Fin 15 → Fin 15 → Fin 15 → Bool,
    (∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) →
    g 6 7 8 = true → g 6 7 9 = true → g 7 8 9 = false → g 6 8 9 = true →
    (∀ a b c d e, a < b → b < c → c < d → d < e →
      g a b c = true → g b c d = true → g c d e ≠ true) →
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
      g a b c = false → g b c d = false → g c d e = false → g d e f ≠ false) →
    (∀ a b c d e f, a < b → b < c → c < f → a < d → d < e → e < f →
      g a b c = true → g b c f = true → g a d e = false → g d e f ≠ false) →
    (∀ a b c d e f, a < b → b < f → a < c → c < d → d < e → e < f →
      g a b f = true → g a c d = false → g c d e = false → g d e f ≠ false) →
    g 3 4 5 = false → g 10 11 12 = true →
    let arc : Fin 15 × Fin 15 → Fin 15 × Fin 15 → Prop := fun x y =>
      (∃ a b c, a < b ∧ b < c ∧ g a b c = true ∧
        ((x = (b,c) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (a,b)))) ∨
      (∃ a b c, a < b ∧ b < c ∧ g a b c = false ∧
        ((x = (a,b) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (b,c)))) ∨
      (∃ a b c d e, a < b ∧ b < c ∧ a < d ∧ d < e ∧
        g a b c = true ∧ g a d e = false ∧ x = (b,c) ∧ y = (d,e)) ∨
      (∃ a b c d e, a < b ∧ a < c ∧ c < d ∧ d < e ∧
        g a c d = false ∧ g c d e = false ∧ x = (a,b) ∧ y = (d,e))
    ∃ a b c d e j k l m, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      g a b c = false ∧ g b c d = false ∧ g c d e = false ∧
      j < k ∧ k < l ∧ l < m ∧ g j k l = true ∧ g k l m = true ∧
      Relation.ReflTransGen arc (d,e) (l,m)

def H3 : Prop :=
  ∀ g : Fin 15 → Fin 15 → Fin 15 → Bool,
    (∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) →
    g 6 7 8 = true → g 6 7 9 = true → g 7 8 9 = false → g 6 8 9 = true →
    (∀ a b c d e, a < b → b < c → c < d → d < e →
      g a b c = true → g b c d = true → g c d e ≠ true) →
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
      g a b c = false → g b c d = false → g c d e = false → g d e f ≠ false) →
    (∀ a b c d e f, a < b → b < c → c < f → a < d → d < e → e < f →
      g a b c = true → g b c f = true → g a d e = false → g d e f ≠ false) →
    (∀ a b c d e f, a < b → b < f → a < c → c < d → d < e → e < f →
      g a b f = true → g a c d = false → g c d e = false → g d e f ≠ false) →
    g 3 4 5 = true → g 10 11 12 = false →
    let arc : Fin 15 × Fin 15 → Fin 15 × Fin 15 → Prop := fun x y =>
      (∃ a b c, a < b ∧ b < c ∧ g a b c = true ∧
        ((x = (b,c) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (a,b)))) ∨
      (∃ a b c, a < b ∧ b < c ∧ g a b c = false ∧
        ((x = (a,b) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (b,c)))) ∨
      (∃ a b c d e, a < b ∧ b < c ∧ a < d ∧ d < e ∧
        g a b c = true ∧ g a d e = false ∧ x = (b,c) ∧ y = (d,e)) ∨
      (∃ a b c d e, a < b ∧ a < c ∧ c < d ∧ d < e ∧
        g a c d = false ∧ g c d e = false ∧ x = (a,b) ∧ y = (d,e))
    ∃ a b c d e j k l m, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      g a b c = false ∧ g b c d = false ∧ g c d e = false ∧
      j < k ∧ k < l ∧ l < m ∧ g j k l = true ∧ g k l m = true ∧
      Relation.ReflTransGen arc (d,e) (l,m)

def H4 : Prop :=
  ∀ g : Fin 15 → Fin 15 → Fin 15 → Bool,
    (∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) →
    g 6 7 8 = true → g 6 7 9 = true → g 7 8 9 = false → g 6 8 9 = true →
    (∀ a b c d e, a < b → b < c → c < d → d < e →
      g a b c = true → g b c d = true → g c d e ≠ true) →
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
      g a b c = false → g b c d = false → g c d e = false → g d e f ≠ false) →
    (∀ a b c d e f, a < b → b < c → c < f → a < d → d < e → e < f →
      g a b c = true → g b c f = true → g a d e = false → g d e f ≠ false) →
    (∀ a b c d e f, a < b → b < f → a < c → c < d → d < e → e < f →
      g a b f = true → g a c d = false → g c d e = false → g d e f ≠ false) →
    g 3 4 5 = true → g 10 11 12 = true →
    let arc : Fin 15 × Fin 15 → Fin 15 × Fin 15 → Prop := fun x y =>
      (∃ a b c, a < b ∧ b < c ∧ g a b c = true ∧
        ((x = (b,c) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (a,b)))) ∨
      (∃ a b c, a < b ∧ b < c ∧ g a b c = false ∧
        ((x = (a,b) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (b,c)))) ∨
      (∃ a b c d e, a < b ∧ b < c ∧ a < d ∧ d < e ∧
        g a b c = true ∧ g a d e = false ∧ x = (b,c) ∧ y = (d,e)) ∨
      (∃ a b c d e, a < b ∧ a < c ∧ c < d ∧ d < e ∧
        g a c d = false ∧ g c d e = false ∧ x = (a,b) ∧ y = (d,e))
    ∃ a b c d e j k l m, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      g a b c = false ∧ g b c d = false ∧ g c d e = false ∧
      j < k ∧ k < l ∧ l < m ∧ g j k l = true ∧ g k l m = true ∧
      Relation.ReflTransGen arc (d,e) (l,m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 h p3 p4 n4 n5 pc3 pc4 nc3 nc4 nc5 packet u v w z
    pos3 pos4 neg4 neg5 bad44 bad35 _ _ _ _ _ _ _ no5 no6
  let i : Fin 15 → Fin 16 := Fin.castSucc
  have lt {a b : Fin 15} (hab : a < b) : i a < i b := hab
  have last (a : Fin 15) : i a < 15 := by change a.val < 15; exact a.isLt
  let g := fun a b c => h (i a) (i b) (i c)
  let S := fun a b => h (i a) (i b) 15 = true
  have force {x : Bool} (hx : x ≠ false) : x = true := by
    cases x
    · exact (hx rfl).elim
    · rfl
  have finish :
      (∀ a b c d, a < b → b < c → c < d →
        (g a b c = g a b d ∧ g a b d = g a c d) ∨
        (g a b c = g a b d ∧ g a c d = g b c d) ∨
        (g a b d = g a c d ∧ g a c d = g b c d)) →
      g 6 7 8 = true → g 6 7 9 = true → g 7 8 9 = false → g 6 8 9 = true →
      (∀ a b c d e, a < b → b < c → c < d → d < e →
        g a b c = true → g b c d = true → g c d e ≠ true) →
      (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
        g a b c = false → g b c d = false → g c d e = false → g d e f ≠ false) →
      (∀ a b c d e f, a < b → b < c → c < f → a < d → d < e → e < f →
        g a b c = true → g b c f = true → g a d e = false → g d e f ≠ false) →
      (∀ a b c d e f, a < b → b < f → a < c → c < d → d < e → e < f →
        g a b f = true → g a c d = false → g c d e = false → g d e f ≠ false) →

      (∀ a b c d e, a < b → b < c → c < d → d < e →
        g a b c = false → g b c d = false → g c d e = false → S d e) →
      (∀ a b c, a < b → b < c → g a b c = true →
        (S b c → S a c) ∧ (S a c → S a b)) →
      (∀ a b c, a < b → b < c → g a b c = false →
        (S a b → S a c) ∧ (S a c → S b c)) →
      (∀ a b c d e, a < b → b < c → a < d → d < e →
        g a b c = true → g a d e = false → S b c → S d e) →
      (∀ a b c d e, a < b → a < c → c < d → d < e →
        g a c d = false → g c d e = false → S a b → S d e) →
      False := by
    intro pp t1 t2 t3 t4 m5 m6 j44 j35 src fw bw j1 j2
    let arc : Fin 15 × Fin 15 → Fin 15 × Fin 15 → Prop := fun x y =>
      (∃ a b c, a < b ∧ b < c ∧ g a b c = true ∧
        ((x = (b,c) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (a,b)))) ∨
      (∃ a b c, a < b ∧ b < c ∧ g a b c = false ∧
        ((x = (a,b) ∧ y = (a,c)) ∨ (x = (a,c) ∧ y = (b,c)))) ∨
      (∃ a b c d e, a < b ∧ b < c ∧ a < d ∧ d < e ∧
        g a b c = true ∧ g a d e = false ∧ x = (b,c) ∧ y = (d,e)) ∨
      (∃ a b c d e, a < b ∧ a < c ∧ c < d ∧ d < e ∧
        g a c d = false ∧ g c d e = false ∧ x = (a,b) ∧ y = (d,e))
    have advance : ∀ x y : Fin 15 × Fin 15, arc x y → S x.1 x.2 → S y.1 y.2 := by
      intro x y hxy
      rcases hxy with ⟨a,b,c,ab,bc,t,hxy⟩ | ⟨a,b,c,ab,bc,t,hxy⟩ |
        ⟨a,b,c,d,e,ab,bc,ad,de,t,r,rfl,rfl⟩ | ⟨a,b,c,d,e,ab,ac,cd,de,t,r,rfl,rfl⟩
      · rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (fw a b c ab bc t).1
        · exact (fw a b c ab bc t).2
      · rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (bw a b c ab bc t).1
        · exact (bw a b c ab bc t).2
      · exact j1 a b c d e ab bc ad de t r
      · exact j2 a b c d e ab ac cd de t r
    have propagate : ∀ x y : Fin 15 × Fin 15, Relation.ReflTransGen arc x y →
        S x.1 x.2 → S y.1 y.2 := by
      intro x y path
      induction path with
      | refl => exact id
      | tail _ step ih => exact fun t => advance _ _ step (ih t)
    have hit : ∃ a b c d e j k l m, a < b ∧ b < c ∧ c < d ∧ d < e ∧
        g a b c = false ∧ g b c d = false ∧ g c d e = false ∧
        j < k ∧ k < l ∧ l < m ∧ g j k l = true ∧ g k l m = true ∧
        Relation.ReflTransGen arc (d,e) (l,m) := by
      cases hl : g 3 4 5 <;> cases hr : g 10 11 12
      · exact h1 g pp t1 t2 t3 t4 m5 m6 j44 j35 hl hr
      · exact h2 g pp t1 t2 t3 t4 m5 m6 j44 j35 hl hr
      · exact h3 g pp t1 t2 t3 t4 m5 m6 j44 j35 hl hr
      · exact h4 g pp t1 t2 t3 t4 m5 m6 j44 j35 hl hr
    obtain ⟨a,b,c,d,e,j,k,l,m,ab,bc,cd,de,p,q,r,jk,kl,lm,t,u',path⟩ := hit
    have pos : S l m := propagate _ _ path (src a b c d e ab bc cd de p q r)
    exact no5 _ _ _ _ _ (lt jk) (lt kl) (lt lm) (last m) ⟨t,u',pos⟩
  refine finish ?_ u v w z ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun a b c d ab bc cd => packet _ _ _ _ (lt ab) (lt bc) (lt cd)
  · exact fun a b c d e ab bc cd de p q r =>
      no5 _ _ _ _ _ (lt ab) (lt bc) (lt cd) (lt de) ⟨p,q,r⟩
  · exact fun a b c d e f ab bc cd de ef p q r s =>
      no6 _ _ _ _ _ _ (lt ab) (lt bc) (lt cd) (lt de) (lt ef) ⟨p,q,r,s⟩
  · intro a b c d e f ab bc cf ad de ef p q r s
    exact bad44 _ _ ⟨pos4 _ _ _ _ (lt ab) (lt bc) (lt cf) p q,
      neg4 _ _ _ _ (lt ad) (lt de) (lt ef) r s⟩
  · intro a b c d e f ab bf ac cd de ef p q r s
    exact bad35 _ _ ⟨pos3 _ _ _ (lt ab) (lt bf) p,
      neg5 _ _ _ _ _ (lt ac) (lt cd) (lt de) (lt ef) q r s⟩
  · intro a b c d e ab bc cd de p q r
    exact force fun x =>
      no6 _ _ _ _ _ _ (lt ab) (lt bc) (lt cd) (lt de) (last e) ⟨p,q,r,x⟩
  · intro a b c ab bc t
    have hp := packet _ _ _ _ (lt ab) (lt bc) (last c)
    unfold g at t
    unfold S
    revert hp t
    grind
  · intro a b c ab bc t
    have hp := packet _ _ _ _ (lt ab) (lt bc) (last c)
    unfold g at t
    unfold S
    revert hp t
    grind
  · intro a b c d e ab bc ad de t r f
    exact force fun x =>
      bad44 _ _ ⟨pos4 _ _ _ _ (lt ab) (lt bc) (last c) t f,
        neg4 _ _ _ _ (lt ad) (lt de) (last e) r x⟩
  · intro a b c d e ab ac cd de t r f
    exact force fun x =>
      bad35 _ _ ⟨pos3 _ _ _ (lt ab) (last b) f,
        neg5 _ _ _ _ _ (lt ac) (lt cd) (lt de) (last e) t r x⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2
