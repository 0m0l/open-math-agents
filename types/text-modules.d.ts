// The Cloudflare Vite plugin imports .txt files as Workers Text modules: the default export is the file's text.
declare module "*.txt" {
  const text: string;
  export default text;
}
