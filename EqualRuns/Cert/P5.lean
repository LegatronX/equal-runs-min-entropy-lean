module
public import EqualRuns.Finite
@[expose] public section
namespace C22

/-- Certificate for the order 5: 3 inequalities. -/
def cert5 : List Step := [
  { row := [-7, 0, 4]
    rays := [[0, 1, 0], [0, 0, 1], [4, 0, 7]]
    certs := [(1, [0, 0, 1])]
    A := 7, G := 0x40008000c00100014, w := 4
    W := 0x30416566279a5a7a },
  { row := [0, 1, 0]
    rays := [[0, 1, 0], [0, 0, 1], [4, 0, 7]]
    certs := []
    A := 0, G := 0x100020003, w := 0
    W := 0x0 },
  { row := [-2, 1, 1]
    rays := [[0, 1, 0], [0, 0, 1], [4, 1, 7], [1, 0, 2]]
    certs := [(1, [0, 0, 1, 0]), (1, [0, 0, 0, 4])]
    A := 2, G := 0x10002000400060008, w := 2
    W := 0x44561f7b }]

theorem check5 : allOK 5 4 cert5 = true := by decide +kernel
end C22
