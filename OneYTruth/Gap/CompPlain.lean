import OneYTruth.Gap.CompTrace

/-! Semantic validity and propositional shape for all logical laws
except the one that specifically requests a new ordinal. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function Numeric
variable {K r m : ℕ} {X R : Type} [LinearOrder X]

def Sound (p : F K r m) := ∀ {R X : Type} [LinearOrder X] (B : Frame K r m ℕ R X),
  B.eqN = Eq → B.eqO = Eq → B.lt = (· < ·) → B.valid p

def Simple (p : F K r m) := Plain p ∧ Sound p

theorem bundle_plain {n : ℕ} (p : Fin n → F K r m) (h : ∀ i, Plain (p i)) :
    Plain (F.bundle p) := by
  have aux (l : List (F K r m)) (a : ∀ x ∈ l, Plain x) :
      Plain (l.foldr F.both F.bot.neg) := by
    induction l with
    | nil => exact ⟨trivial,trivial⟩
    | cons x l ih =>
      exact ⟨⟨a _ List.mem_cons_self,ih (fun _ z => a _ (List.mem_cons_of_mem _ z)),trivial⟩,trivial⟩
  apply aux
  simpa using h

theorem calls_simple (j : Fin r) (u w : Keys K ℕ) (a b : Vars m)
    (e : a.real = b.real) : Simple (F.congrCall j u w a b) := by
  constructor
  · unfold F.congrCall
    refine ⟨bundle_plain _ (fun _ => trivial),bundle_plain _ (fun _ => trivial),
      bundle_plain _ (fun _ => trivial),?_⟩
    simp [F.iff,F.both,F.neg,F.bot,Plain]
  intro R X _ B en eo _ v
  unfold F.congrCall
  change B.holds v (F.bundle _) → B.holds v (F.bundle _) → B.holds v (F.bundle _) →
    B.holds v (F.iff _ _)
  intro hu hn ho
  rw [F.bundle_real] at hu hn ho
  simp only [Frame.holds,Frame.atom,en,eo] at hu hn ho
  have key : v.ord ∘ u = v.ord ∘ w := funext hu
  have args : v.arg a = v.arg b := by
    unfold Val.arg
    rw [e,show v.num ∘ a.num = v.num ∘ b.num from funext hn,
      show v.ord ∘ a.ord = v.ord ∘ b.ord from funext ho]
  rw [F.holds_iff]
  simp only [Frame.holds,Frame.atom,args,key]

theorem law_split {p : F K r m} (h : Law p) :
    Simple p ∨ ∃ i j : ℕ, i ≠ j ∧ p = F.ex .ord j (.atom (.below i j)) := by
  cases h with
  | later i j ne => exact .inr ⟨_,_,ne,rfl⟩
  | calls j u w a b e => exact .inl (calls_simple j u w a b e)
  | _ =>
    left
    constructor
    · simp [F.either,F.both,F.iff,F.neg,F.bot,Plain]
    intro R X _ B en eo el v
    simp only [F.either_real,F.holds_neg,F.holds_iff,Frame.holds,Frame.atom,en,eo,el]
    all_goals first
    | exact lt_trichotomy _ _
    | exact lt_irrefl _
    | exact fun a b => lt_trans a b
    | grind

end OmegaY.PTO.Gap.Comp
