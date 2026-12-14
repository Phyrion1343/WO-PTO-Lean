import OneYTruth.Gap.NamePlace

/-!
# Reserving finite space for the clock

The cover uses two columns per full block and two columns of
the final forty. The coefficient leaves additional columns available.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}

open PacketTower
theorem below_four (H : HeadData V) {n : ℕ} (k : 4 ≤ n) (h : Check.NatAt V n a) :
    ∃ x y, Mem V x a ∧ Mem V y a ∧ Mem V x y := by
  obtain ⟨w,e,m⟩ := Check.in_omega H 4
  have g : PacketTower.Below V w a := by
    induction n, k using Nat.le_induction generalizing a with
    | base =>
      obtain rfl := Check.unique H 4 e h
      exact fun _ m => m
    | succ n _ ih =>
      obtain ⟨t,b,p⟩ := h
      exact fun z m => (p _).mpr (.inl (ih b z m))
  obtain ⟨u,⟨v,_,l⟩,q⟩ := e
  have t := (l v).mpr (.inr rfl)
  exact ⟨v,u,g _ ((q _).mpr (.inl t)),g _ ((q _).mpr (.inr rfl)),t⟩

structure Slots (V : ℕ → U → U → Prop) (n l : U) where
  tag : U → Bool → U → Prop
  total : ∀ i, Mem V i n → ∀ e, ∃ v, Mem V v l ∧ tag i e v
  strict : ∀ {i j e f x y}, Mem V i n → Mem V j n →
    (Mem V i j ∨ i = j ∧ e = false ∧ f = true) → tag i e x → tag j f y → Mem V x y
  unique : ∀ {i e x y}, Mem V i n → tag i e x → tag i e y → x = y
  small : ∀ {U : Type} {T : ℕ → U → U → Prop} {G : HeadData T} (C : Coding G V) (e),
    C.Binary (fun i v => tag i e v)

theorem num_mem (H : HeadData V) {a b : U} {m n : ℕ} (p : Check.NatAt V m a)
    (q : Check.NatAt V n b) (h : m < n) : Mem V a b := by
  induction n,h using Nat.le_induction generalizing b with
  | base =>
    obtain ⟨v,r,l⟩ := q
    exact (l _).mpr (.inr (Check.unique H _ p r))
  | succ n _ ih =>
    obtain ⟨v,r,l⟩ := q
    exact (l _).mpr (.inl (ih r))

theorem slot_exists (H : HeadData V) {n u m l : U}
    (mx : Check.NatAt V 4 x) (my : Check.NatAt V 40 y)
    (s : Check.Succ V n u) (t : Thin.Index.Times V x n m) (p : Thin.Index.Plus V m y l) :
    ∃ d v w, Mem V d v ∧ Mem V v w ∧ Mem V w l ∧ Nonempty (Slots V u d) := by
  obtain ⟨i,j,mi,mj,h⟩ := below_four H le_rfl mx
  obtain ⟨z,_,z'⟩ := PacketTower.zero H
  obtain ⟨o,o'⟩ := PacketTower.one H
  have zu := zero_in_one H z' o'
  obtain ⟨f,vf,_⟩ := Check.in_omega H 5
  obtain ⟨g,vg,_⟩ := Check.in_omega H 6
  have below := num_mem H mx my (by decide)
  obtain ⟨A⟩ := chart t
  obtain ⟨B⟩ := chart p
  obtain ⟨d,rd⟩ := B.total o x (.inr ⟨o',below⟩)
  obtain ⟨vf',rf⟩ := B.total o f (.inr ⟨o',num_mem H vf my (by decide)⟩)
  obtain ⟨vg',rg⟩ := B.total o g (.inr ⟨o',num_mem H vg my (by decide)⟩)
  let v := fun e : Bool => if e then j else i
  have val (e) : Mem V (v e) x := by cases e; exact mi; exact mj
  let R := fun k e w => (∃ b, Mem V b m ∧ Thin.Index.Row V A.graph k (v e) b ∧
    Thin.Index.Row V B.graph z b w) ∨ (k = n ∧ Thin.Index.Row V B.graph o (v e) w)
  refine ⟨d,vf',vg',(B.cmp _ _ _ rd _ _ _ rf).2.mpr (.inr ⟨rfl,num_mem H mx vf (by decide)⟩),
    (B.cmp _ _ _ rf _ _ _ rg).2.mpr (.inr ⟨rfl,num_mem H vf vg (by decide)⟩),
    (B.clean.typed rg).2,⟨⟨R,?_,?_,?_,?_⟩⟩⟩
  · intro k mk e
    rcases (s _).mp mk with m|rfl
    · obtain ⟨b,rb⟩ := A.total k _ ⟨m,val e⟩
      have h := (A.clean.typed rb).2
      obtain ⟨w,rw⟩ := B.total _ _ (.inl ⟨z',h⟩)
      exact ⟨w,(B.cmp _ _ _ rw _ _ _ rd).2.mpr (.inl zu),.inl ⟨_,h,rb,rw⟩⟩
    obtain ⟨w,rw⟩ := B.total _ _ (.inr ⟨o',p.2.1.1 _ below _ (val e)⟩)
    exact ⟨w,(B.cmp _ _ _ rw _ _ _ rd).2.mpr (.inr ⟨rfl,val e⟩),.inr ⟨rfl,rw⟩⟩
  · rintro a b e f k l _ mb q (⟨v,_,r,p⟩|⟨rfl,p⟩) (⟨w,_,r',p'⟩|⟨rfl,p'⟩)
    · apply (B.cmp _ _ _ p _ _ _ p').2.mpr
      refine .inr ⟨rfl,(A.cmp _ _ _ r _ _ _ r').2.mpr ?_⟩
      rcases q with m|⟨rfl,rfl,rfl⟩
      · exact .inl m
      exact .inr ⟨rfl,h⟩
    · exact (B.cmp _ _ _ p _ _ _ p').2.mpr (.inl zu)
    · have ml := (A.clean.typed r').1.1
      rcases q with m|⟨rfl,_⟩
      · exact (Canonical.irreflexive H _ (t.2.1.1 _ ml _ m)).elim
      exact (Canonical.irreflexive H _ ml).elim
    · rcases q with m|⟨_,rfl,rfl⟩
      · exact (Canonical.irreflexive H _ m).elim
      exact (B.cmp _ _ _ p _ _ _ p').2.mpr (.inr ⟨rfl,h⟩)
  · rintro a e k l _ (⟨v,_,r,p⟩|⟨rfl,p⟩) (⟨w,_,r',p'⟩|⟨e',p'⟩)
    · exact (B.cmp _ _ _ p _ _ _ p').1.mpr ⟨rfl,(A.cmp _ _ _ r _ _ _ r').1.mpr ⟨rfl,rfl⟩⟩
    · exact (Canonical.irreflexive H _ (e' ▸ (A.clean.typed r).1.1)).elim
    · exact (Canonical.irreflexive H _ (A.clean.typed r').1.1).elim
    exact (B.cmp _ _ _ p _ _ _ p').1.mpr ⟨rfl,rfl⟩
  intro U T G C e X Γ f g a b
  let k := Coding.Computed.new C Γ
  refine Def.or (Coding.Computed.ex (C := C)
    (P := fun t u => Mem V u m ∧ Thin.Index.Row V A.graph (f t) (v e) u ∧
      Thin.Index.Row V B.graph z u (g t)) ?_) ?_
  · exact (k.mem (.const C m)).and ((Coding.Computed.row _ (a.fst _) (.const C _) k).and
      (Coding.Computed.row _ (.const C _) k (b.fst _)))
  exact (a.eq (.const C _)).and (Coding.Computed.row _ (.const C _) (.const C _) b)

#print axioms slot_exists
end OmegaY.PTO.Gap.Thin.HeadClock
