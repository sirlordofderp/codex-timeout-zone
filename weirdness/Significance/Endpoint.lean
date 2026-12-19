import Init
/- Trevor Ponto's ₩. Codex verification of the Boolean witness step.
   a,b mean positive lower endpoint. x,y mean strictly above that endpoint.
   For nonnegative numbers these are the three excess terms of a product.
   The order and real-number interpretation are in the written proof. -/
namespace Endpoint

def gap (a b x y : Bool) : Bool :=
  (a && y) || (b && x) || (x && y)

theorem product_cases (a b x y : Bool) :
    (!gap a b x y) =
    (if a && b then !x && !y else ((!a && !x) || (!b && !y))) := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

inductive Expr (I : Type) where
  | leaf (i : I)
  | plus (l r : Expr I)
  | times (l r : Expr I)

variable {I : Type}
def pos (p : I → Bool) : Expr I → Bool
  | .leaf i => p i
  | .plus l r => pos p l || pos p r
  | .times l r => pos p l && pos p r

def excess (p g : I → Bool) : Expr I → Bool
  | .leaf i => g i
  | .plus l r => excess p g l || excess p g r
  | .times l r => gap (pos p l) (pos p r) (excess p g l) (excess p g r)

theorem mono (p g h : I → Bool) (inc : ∀ i, g i = true → h i = true)
    (e : Expr I) : excess p g e = true → excess p h e = true := by
  induction e with
  | leaf i => exact inc i
  | plus l r hl hr =>
    simp only [excess, Bool.or_eq_true]
    exact Or.imp hl hr
  | times l r hl hr =>
    simp only [excess, gap, Bool.or_eq_true, Bool.and_eq_true]
    intro hyp
    exact hyp.imp (Or.imp (And.imp_right hr) (And.imp_right hl)) (And.imp hl hr)

theorem witness {X : Type} (p : I → Bool) (actual : X → I → Bool)
    (w : X) (joint : ∀ x i, actual w i = true → actual x i = true)
    (e : Expr I) :
    excess p (actual w) e = true ↔ ∀ x, excess p (actual x) e = true :=
  ⟨fun h x => mono p _ _ (joint x) e h, fun h => h w⟩
#print axioms product_cases
#print axioms mono
#print axioms witness
end Endpoint
