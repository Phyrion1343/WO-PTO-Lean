import OneYTruth.Gap.NameAlphabet

/-! # Internal finite multiples of the powers, with no external recursion on n -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

variable {a b c d n : S.Obj}

theorem bit_pair :
    ∃ x y t, Mem P t M.head.omega ∧ Mem P x t ∧ Mem P y t ∧ Mem P x y := by
  obtain ⟨x,m,_⟩ := PacketTower.zero M.head
  obtain ⟨y,l,p⟩ := M.head.least.1.2 _ m
  obtain ⟨t,r,u⟩ := M.head.least.1.2 _ l
  have h := (p x).mpr (.inr rfl)
  exact ⟨x,y,t,r,(u _).mpr (.inl h),(u _).mpr (.inr rfl),h⟩

theorem finite_multiple (q : Query S C) (D : M.FullDigits)
    (ob : Head.Ord P b) (B : Fold C (k+1) b)
    (mn : Mem P n M.head.omega) : ∃ d, Thin.Index.Times P b n d := by
  obtain ⟨x,y,t,mt,mx,my,lt⟩ := M.bit_pair
  let digit := fun e : Bool => if e then y else x
  have h (e) : Mem P (digit e) t := by cases e; exact mx; exact my
  obtain ⟨c,s,m⟩ := M.finite_op q D mt mn true
  obtain ⟨A⟩ := PacketTower.chart s
  obtain ⟨l,rfl⟩ := M.numbers c m
  let R := fun i j (u : Index H k) => ∃ e,
    Thin.Index.Row P A.graph i (digit e) (M.nat (ofLex u).1).val ∧ B.tag j e (ofLex (ofLex u).2)
  refine M.operation q ob s.2.1 ⟨R,l,?_,?_,?_⟩
  · intro i j p
    obtain ⟨e,u,z⟩ := B.total _ p.2
    obtain ⟨v,r⟩ := A.total _ _ ⟨p.1,h e⟩
    have u' := (A.clean.typed r).2
    obtain ⟨w,rfl⟩ := M.numbers v ((omega_ord M.head).1 _ m _ u')
    exact ⟨toLex (w,toLex u),M.nat_strict.mp u',e,r,z⟩
  · letI := numOrder H
    rintro i j i' j' u v p t h ⟨e,g,r⟩ ⟨f,z,w⟩
    apply Prod.Lex.lt_iff.mpr
    have cmp := A.cmp _ _ _ g _ _ _ z
    rcases h with a|⟨rfl,a⟩
    · exact .inl (M.nat_strict.mp (cmp.2.mpr (.inl a)))
    rcases B.strict p.2 t.2 a r w with ⟨rfl,rfl⟩|⟨rfl,a⟩
    · exact .inl (M.nat_strict.mp (cmp.2.mpr (.inr ⟨rfl,lt⟩)))
    exact .inr ⟨M.natural.mp (cmp.1.mpr ⟨rfl,rfl⟩),a⟩
  intro Z Δ i j u h t v
  refine Def.any H.carrier ?_
  intro e
  exact (Coding.Computed.row _ h (.const C (digit e)) (M.nat_query q v.first)).and
    (B.read e _ t v.rest)

theorem cut_exists (q : Query S C) (D : M.FullDigits) (n : Num P) :
    ∃ b c, Check.Cut P (k+1) n.val M.head.height b c := by
  obtain ⟨x,x',p⟩ := Check.in_omega M.head 4
  obtain ⟨y,y',r⟩ := Check.in_omega M.head 40
  obtain ⟨m,g,u⟩ := M.finite_op q D ((M.head.numbers _).mp p) ((M.head.numbers _).mp n.property) true
  obtain ⟨l,h,v⟩ := M.finite_op q D u ((M.head.numbers _).mp r) false
  obtain ⟨b,t,o,⟨F⟩⟩ := M.alphabet_power q D M.head.height_ord (.inl fun _ m => m)
  obtain ⟨c,w⟩ := M.finite_multiple q D o F v
  exact ⟨b,c,t,x,y,m,l,x',y',g,h,w⟩

theorem length_exists (q : Query S C) (D : M.FullDigits) (n : Num P) :
    ∃ d a m b, Check.Succ P M.head.height a ∧ Check.Succ P n.val m ∧
      Thin.Index.Power P (k+1) a b ∧ Thin.Index.Times P b m d ∧ Nonempty (Fold C (k+1) b) := by
  obtain ⟨a,p⟩ := M.successor M.head.height_ord
  obtain ⟨m,u,t⟩ := M.head.least.1.2 _ ((M.head.numbers _).mp n.property)
  obtain ⟨b,g,o,⟨F⟩⟩ := M.alphabet_power q D (ord_succ M.head.height_ord p) (.inr p)
  obtain ⟨d,v⟩ := M.finite_multiple q D o F u
  exact ⟨d,a,m,b,p,t,g,v,⟨F⟩⟩

#print axioms cut_exists
#print axioms length_exists
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
