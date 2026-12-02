
fn main() {
    println!("apply ListNil");
    println!("constant []");
    for i in (32..=126).rev() {

        println!("dup 0");
        // tail
        println!("constant {}", char::from(i));
        // tail head
        println!("dup_string 0");
        // tail head head
        println!("dup_string 2");
        // tail head head tail
        println!("apply ListCons");
        // tail head
        println!("constant [[");
        // tail head [[
        println!("dup_string 1");
        // tail head [[ head
        println!("concat");
        // tail head "[[head"
        println!("constant ]");
        // tail head "[[head" ]
        println!("concat");
        // tail head "[[head]"
        println!("dup_string 2");
        // tail head "[[head]" tail
        println!("concat");
        // tail head "[[head]tail"
        println!("constant ]");
        // tail head "[[head]tail" ]
        println!("concat");
        
        // tail head "[[head]tail]"
        println!("keep_string 1");
        // tail "[[head]tail]"
    }
    let mut strings_depth = 95;
    let mut proof_depth = 95;
    let alpha_list_base = proof_depth;
    let alpha_list_base_strings = strings_depth;
    // println!("show");

    for i in (32..=126).rev() {
        let n = (proof_depth - alpha_list_base) + (i - 32);
        let m = (strings_depth - alpha_list_base_strings) + (i - 32);
        println!("dup_string {}", m);
        println!("dup {}", n);
        println!("apply TailOfHere");
        proof_depth += 1;
    }
    let tail_of_base = proof_depth;

    println!("apply AsciiDef");
    proof_depth += 1;
    let a = 97;
    println!("dup {}", (proof_depth - tail_of_base) + (a - 32));
    for i in (32..97).rev() {
        println!("constant {}", char::from(i));
        strings_depth += 1;
        println!("dup_string {}", (strings_depth - alpha_list_base_strings) + (a - 32));
        strings_depth += 1;
        println!("dup_string {}", (strings_depth - alpha_list_base_strings) + (i - 32 + 1));
        strings_depth += 1;
        println!("apply TailOfThere");
        strings_depth -= 3;
    }
    let b = 98;
    println!("constant a");
    strings_depth += 1;
    println!("dup_string {}", (strings_depth - alpha_list_base_strings) + (b - 32));
    strings_depth += 1;
    println!("dup_string {}", (strings_depth - alpha_list_base_strings));
    strings_depth += 1;
    // println!("dup {}", (proof_depth - tail_of_base) + (a - 32));
    println!("apply Member");
    strings_depth -= 3;
    println!("dup_string {}", (strings_depth - alpha_list_base_strings));
    println!("constant a");
    println!("apply CharDef");




    println!("show");
}